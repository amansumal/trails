// Trail network logic: routing, finger-trace matching, and "which segments did I hike".
// No map or DOM code in here, so it can be tested on its own (see tests/).

// ---------------------------------------------------------------- geometry

const R = 6371008.8;
const toRad = (d) => (d * Math.PI) / 180;

export function haversine(a, b) {
  const p1 = toRad(a[1]), p2 = toRad(b[1]);
  const dp = p2 - p1, dl = toRad(b[0] - a[0]);
  const h = Math.sin(dp / 2) ** 2 + Math.cos(p1) * Math.cos(p2) * Math.sin(dl / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(h));
}

// Local flat projection (metres). Accurate to well under 1% across a single park.
function makeProjector(lat0) {
  const kx = 111320 * Math.cos(toRad(lat0));
  const ky = 110574;
  return (p) => [p[0] * kx, p[1] * ky];
}

function pointSegDist(p, a, b) {
  const dx = b[0] - a[0], dy = b[1] - a[1];
  const L = dx * dx + dy * dy;
  let t = L ? ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L : 0;
  t = Math.max(0, Math.min(1, t));
  const x = a[0] + t * dx, y = a[1] + t * dy;
  return { d: Math.hypot(p[0] - x, p[1] - y), t };
}

export function lineLength(coords) {
  let s = 0;
  for (let i = 1; i < coords.length; i++) s += haversine(coords[i - 1], coords[i]);
  return s;
}

// Evenly spaced points along a polyline (always keeps the first and last point).
export function resample(coords, step) {
  if (coords.length < 2) return coords.slice();
  const out = [coords[0]];
  let carry = 0;
  for (let i = 1; i < coords.length; i++) {
    const a = coords[i - 1], b = coords[i];
    const d = haversine(a, b);
    if (d === 0) continue;
    let pos = step - carry;
    while (pos <= d) {
      const t = pos / d;
      out.push([a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])]);
      pos += step;
    }
    carry = d - (pos - step);
  }
  const last = coords[coords.length - 1];
  const prev = out[out.length - 1];
  if (prev[0] !== last[0] || prev[1] !== last[1]) out.push(last);
  return out;
}

// ---------------------------------------------------------------- min-heap

class Heap {
  constructor() { this.k = []; this.v = []; }
  get size() { return this.k.length; }
  push(key, val) {
    const k = this.k, v = this.v;
    let i = k.length;
    k.push(key); v.push(val);
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (k[p] <= key) break;
      k[i] = k[p]; v[i] = v[p]; i = p;
    }
    k[i] = key; v[i] = val;
  }
  pop() {
    const k = this.k, v = this.v;
    const topK = k[0], topV = v[0];
    const lk = k.pop(), lv = v.pop();
    if (k.length) {
      let i = 0;
      const n = k.length;
      for (;;) {
        let c = 2 * i + 1;
        if (c >= n) break;
        if (c + 1 < n && k[c + 1] < k[c]) c++;
        if (k[c] >= lk) break;
        k[i] = k[c]; v[i] = v[c]; i = c;
      }
      k[i] = lk; v[i] = lv;
    }
    return [topK, topV];
  }
}

// ---------------------------------------------------------------- graph

export function edgeKey(net, e) {
  // Stable across data rebuilds (edge ids are not): OSM way + both end coordinates.
  const a = net.nodes[e.nodes[0]], b = net.nodes[e.nodes[e.nodes.length - 1]];
  const ends = [`${a[0].toFixed(5)},${a[1].toFixed(5)}`, `${b[0].toFixed(5)},${b[1].toFixed(5)}`].sort();
  return `${e.osm}:${ends[0]}:${ends[1]}`;
}

export function buildGraph(net) {
  const n = net.nodes.length;
  const lat0 = (net.bbox[1] + net.bbox[3]) / 2;
  const proj = makeProjector(lat0);
  const xy = net.nodes.map(proj);
  const adj = Array.from({ length: n }, () => []);
  const pairEdge = new Map();
  for (const e of net.edges) {
    for (let i = 1; i < e.nodes.length; i++) {
      const a = e.nodes[i - 1], b = e.nodes[i];
      if (a === b) continue;
      const d = haversine(net.nodes[a], net.nodes[b]);
      adj[a].push([b, d, e.id]);
      adj[b].push([a, d, e.id]);
      const key = a < b ? `${a}-${b}` : `${b}-${a}`;
      if (!pairEdge.has(key)) pairEdge.set(key, e.id);
    }
  }
  // grid spatial index over nodes
  const cell = 200;
  const grid = new Map();
  xy.forEach((p, i) => {
    if (!adj[i].length) return;
    const k = `${Math.floor(p[0] / cell)},${Math.floor(p[1] / cell)}`;
    let arr = grid.get(k);
    if (!arr) grid.set(k, (arr = []));
    arr.push(i);
  });
  const edgeById = new Map(net.edges.map((e) => [e.id, e]));
  const g = { net, n, xy, adj, pairEdge, proj, grid, cell, edgeById, penalty: new Map(), avoid: true };
  setPenalties(g, {});
  return g;
}

/**
 * Route finding treats paths you'd rather avoid as longer, so it only uses them when
 * there's no real alternative: unofficial/informal paths count 6x, trails shared with
 * ATVs/dirt bikes 4x. Pass false to allow either.
 */
export function setPenalties(g, { unofficial = true, motorized = true } = {}) {
  g.penalty.clear();
  for (const e of g.net.edges) {
    let f = 1;
    if (unofficial && e.u) f = Math.max(f, 6);
    if (motorized && e.m) f = Math.max(f, 4);
    if (f > 1) g.penalty.set(e.id, f);
  }
}

// Graph nodes within `radius` metres of a lon/lat, nearest first.
export function nearbyNodes(g, lonlat, radius) {
  const p = g.proj(lonlat);
  const r = Math.ceil(radius / g.cell);
  const cx = Math.floor(p[0] / g.cell), cy = Math.floor(p[1] / g.cell);
  const out = [];
  for (let dx = -r; dx <= r; dx++) {
    for (let dy = -r; dy <= r; dy++) {
      const arr = g.grid.get(`${cx + dx},${cy + dy}`);
      if (!arr) continue;
      for (const i of arr) {
        const d = Math.hypot(g.xy[i][0] - p[0], g.xy[i][1] - p[1]);
        if (d <= radius) out.push({ i, d });
      }
    }
  }
  out.sort((a, b) => a.d - b.d);
  return out;
}

// Nearest trail point. While avoiding unofficial paths, a point on an official trail wins
// unless it's much farther away than the nearest unofficial one.
export function nearestNode(g, lonlat, maxRadius = 5000) {
  const official = (i) => g.adj[i].some(([, , eid]) => !g.penalty.get(eid));
  for (let r = 100; r <= maxRadius; r *= 2) {
    const c = nearbyNodes(g, lonlat, r);
    if (!c.length) continue;
    if (!g.avoid || official(c[0].i)) return c[0];
    const off = nearbyNodes(g, lonlat, Math.max(r, c[0].d * 3 + 60)).find((x) => official(x.i));
    return off && off.d <= c[0].d * 3 + 60 ? off : c[0];
  }
  return null;
}

// Dijkstra from `src`, stopping once all `targets` are settled or `maxDist` is passed.
function dijkstra(g, src, targets, maxDist = Infinity) {
  const dist = new Map([[src, 0]]);
  const prev = new Map();
  const left = targets ? new Set(targets) : null;
  const h = new Heap();
  h.push(0, src);
  while (h.size) {
    const [d, u] = h.pop();
    if (d > (dist.get(u) ?? Infinity)) continue;
    if (d > maxDist) break;
    if (left) {
      left.delete(u);
      if (!left.size) break;
    }
    for (const [v, w, eid] of g.adj[u]) {
      const nd = d + (g.avoid ? w * (g.penalty.get(eid) || 1) : w);
      if (nd < (dist.get(v) ?? Infinity)) {
        dist.set(v, nd);
        prev.set(v, u);
        h.push(nd, v);
      }
    }
  }
  return { dist, prev };
}

function walkBack(prev, src, dst) {
  const path = [dst];
  let u = dst;
  while (u !== src) {
    u = prev.get(u);
    if (u === undefined) return null;
    path.push(u);
  }
  return path.reverse();
}

export function shortestPath(g, a, b, maxDist = Infinity) {
  if (a === b) return { nodes: [a], dist: 0 };
  const { dist, prev } = dijkstra(g, a, [b], maxDist);
  if (!dist.has(b)) return null;
  const nodes = walkBack(prev, a, b);
  return nodes ? { nodes, dist: dist.get(b) } : null;
}

function joinPaths(paths) {
  const out = [];
  for (const p of paths) {
    for (const i of p) if (out[out.length - 1] !== i) out.push(i);
  }
  return out;
}

// ---------------------------------------------------------------- tap-to-route

// Snap each tapped point to the closest trail point and chain shortest paths.
export function routeThroughPoints(g, points) {
  const snapped = points.map((p) => nearestNode(g, p));
  if (snapped.some((s) => !s)) return { error: "A point is too far from any trail." };
  const legs = [];
  for (let i = 1; i < snapped.length; i++) {
    const sp = shortestPath(g, snapped[i - 1].i, snapped[i].i);
    if (!sp) return { error: "Those points aren't connected by trails." };
    legs.push(sp.nodes);
  }
  return { nodes: snapped.length === 1 ? [snapped[0].i] : joinPaths(legs), snapped: snapped.map((s) => s.i) };
}

// ---------------------------------------------------------------- getting to a place

/**
 * Shortest trail path from `src` to whichever of `targets` is closest by trail.
 * Returns { target, nodes (ordered from the target to src), dist } or null. Used for
 * "route from the nearest parking lot to this waterfall".
 */
export function nearestByTrail(g, src, targets, maxDist = 40000) {
  const dist = new Map([[src, 0]]);
  const prev = new Map();
  const h = new Heap();
  h.push(0, src);
  while (h.size) {
    const [d, u] = h.pop();
    if (d > (dist.get(u) ?? Infinity)) continue;
    if (d > maxDist) break;
    if (targets.has(u)) {
      const path = walkBack(prev, src, u);
      return { target: u, nodes: path.reverse(), dist: d };
    }
    for (const [v, w, eid] of g.adj[u]) {
      const nd = d + (g.avoid ? w * (g.penalty.get(eid) || 1) : w);
      if (nd < (dist.get(v) ?? Infinity)) { dist.set(v, nd); prev.set(v, u); h.push(nd, v); }
    }
  }
  return null;
}

// ---------------------------------------------------------------- building a route piece by piece

/**
 * A custom route is a list of pieces (arrays of graph nodes). Each new piece
 * starts where the route currently ends; any gap is filled with the shortest
 * trail path. Undo = drop the last piece.
 */
export function routeNodes(pieces) {
  return joinPaths(pieces);
}
const routeEnd = (pieces) => {
  const last = pieces[pieces.length - 1];
  return last ? last[last.length - 1] : null;
};

// Piece for a tapped point: shortest path from the route's end to the nearest trail point.
export function pieceToPoint(g, pieces, lonlat) {
  const s = nearestNode(g, lonlat);
  if (!s) return { error: "That spot is too far from any trail." };
  const end = routeEnd(pieces);
  if (end === null) return { piece: [s.i] };
  const sp = shortestPath(g, end, s.i);
  if (!sp) return { error: "That spot isn't connected to your route by trails." };
  return { piece: sp.nodes };
}

// Piece for a matched finger stroke: connector from the route's end, then the stroke.
export function pieceFromStroke(g, pieces, strokeNodes) {
  const end = routeEnd(pieces);
  if (end === null || end === strokeNodes[0]) return { piece: strokeNodes };
  const sp = shortestPath(g, end, strokeNodes[0]);
  if (!sp) return { error: "That line isn't connected to your route by trails." };
  return { piece: joinPaths([sp.nodes, strokeNodes]) };
}

// Piece for a tapped trail segment (junction to junction), walked in whichever
// direction continues the route. May flip a lone first segment so the two join.
export function pieceFromSegment(g, pieces, edgeId) {
  const e = g.edgeById.get(edgeId);
  if (!e) return { error: "Unknown segment." };
  const fwd = e.nodes, rev = e.nodes.slice().reverse();
  const a = fwd[0], b = fwd[fwd.length - 1];
  if (!pieces.length) return { piece: fwd };
  // a single segment so far can be turned around to meet the new one
  if (pieces.length === 1 && pieces[0].length > 1) {
    const first = pieces[0];
    const start = first[0], end = first[first.length - 1];
    if ((start === a || start === b) && end !== a && end !== b) {
      return { piece: start === a ? fwd : rev, flipFirst: true };
    }
  }
  const end = routeEnd(pieces);
  if (end === a) return { piece: fwd };
  if (end === b) return { piece: rev };
  const { dist, prev } = dijkstra(g, end, [a, b]);
  const da = dist.get(a) ?? Infinity, db = dist.get(b) ?? Infinity;
  if (!isFinite(da) && !isFinite(db)) return { error: "That segment isn't connected to your route by trails." };
  const entry = da <= db ? a : b;
  const connector = walkBack(prev, end, entry);
  return { piece: joinPaths([connector, entry === a ? fwd : rev]) };
}

// Piece that returns to the start of the route.
export function pieceToClose(g, pieces) {
  if (!pieces.length) return { error: "Add something to your route first." };
  const start = pieces[0][0], end = routeEnd(pieces);
  if (start === end) return { error: "Your route is already a loop." };
  const sp = shortestPath(g, end, start);
  if (!sp) return { error: "There's no trail back to your start." };
  return { piece: sp.nodes };
}

// ---------------------------------------------------------------- finger-trace matching (HMM / Viterbi)

/**
 * Turn a sloppy hand-drawn line into the most likely sequence of trails.
 * Same idea as GPS map matching: each sample point has a few candidate trail
 * points nearby (closer = likelier), and moving between candidates is likelier
 * when the trail distance is close to the straight-line distance drawn.
 *
 * tolerance: how far (metres) the finger may be off the trail. The UI scales
 * this with zoom, since a fingertip covers more ground zoomed out.
 */
export function matchTrace(g, trace, opts = {}) {
  const was = g.avoid;
  g.avoid = false;   // follow what was drawn, even along unofficial paths
  try { return matchTraceInner(g, trace, opts); } finally { g.avoid = was; }
}

function matchTraceInner(g, trace, { tolerance = 120 } = {}) {
  const total = lineLength(trace);
  if (total < 1) return { error: "Draw a longer line." };
  const step = Math.min(Math.max(total / 80, 20), tolerance);
  const samples = resample(trace, step);
  const sigma = tolerance / 2;
  const beta = Math.max(step, 40);
  const perEdge = 2;   // candidates kept per trail segment
  const maxCand = 8;

  const candidatesFor = (p) => {
    const near = nearbyNodes(g, p, tolerance);
    const seen = new Map();
    const out = [];
    for (const c of near) {
      // edge identity of the candidate: the first segment it belongs to
      const eid = g.adj[c.i][0][2];
      const used = seen.get(eid) || 0;
      if (used >= perEdge) continue;
      seen.set(eid, used + 1);
      out.push(c);
      if (out.length >= maxCand) break;
    }
    return out;
  };

  // layers: [{ p, cands: [{i, d, cost, back}] }]
  let prevLayer = null;
  const layers = [];
  let skipped = 0;
  for (const p of samples) {
    const cands = candidatesFor(p);
    if (!cands.length) { skipped++; continue; }
    const emit = (d) => (d * d) / (2 * sigma * sigma);
    if (!prevLayer) {
      const layer = { p, cands: cands.map((c) => ({ ...c, cost: emit(c.d), back: -1 })) };
      layers.push(layer);
      prevLayer = layer;
      continue;
    }
    const gc = haversine(prevLayer.p, p);
    const maxDist = gc * 3 + 2 * tolerance + 200;
    const targets = cands.map((c) => c.i);
    const next = cands.map((c) => ({ ...c, cost: Infinity, back: -1 }));
    prevLayer.cands.forEach((pc, pi) => {
      if (!isFinite(pc.cost)) return;
      const { dist } = dijkstra(g, pc.i, targets, maxDist);
      next.forEach((nc) => {
        const rd = dist.get(nc.i);
        if (rd === undefined) return;
        const cost = pc.cost + Math.abs(rd - gc) / beta + emit(nc.d);
        if (cost < nc.cost) { nc.cost = cost; nc.back = pi; }
      });
    });
    if (next.every((c) => !isFinite(c.cost))) { skipped++; continue; } // unreachable: ignore this sample
    const layer = { p, cands: next };
    layers.push(layer);
    prevLayer = layer;
  }
  if (layers.length < 2) return { error: "Couldn't find trails along that line. Try drawing closer to the trails or zooming in." };

  // backtrack
  const last = layers[layers.length - 1].cands;
  let bi = last.reduce((b, c, i) => (c.cost < last[b].cost ? i : b), 0);
  const chosen = [];
  for (let li = layers.length - 1; li >= 0; li--) {
    const c = layers[li].cands[bi];
    chosen.push(c.i);
    bi = c.back;
  }
  chosen.reverse();

  // expand into a continuous path
  const legs = [];
  for (let i = 1; i < chosen.length; i++) {
    if (chosen[i] === chosen[i - 1]) continue;
    const sp = shortestPath(g, chosen[i - 1], chosen[i]);
    if (sp) legs.push(sp.nodes);
  }
  const nodes = legs.length ? joinPaths(legs) : [chosen[0]];
  return { nodes: removeSpurs(nodes), skipped, samples: samples.length };
}

// Drop tiny out-and-back blips (A-B-A) that matching can leave at junctions.
function removeSpurs(nodes) {
  let changed = true;
  let out = nodes.slice();
  while (changed) {
    changed = false;
    const res = [];
    for (const n of out) {
      if (res.length >= 2 && res[res.length - 2] === n) {
        res.pop();
        changed = true;
      } else if (res[res.length - 1] !== n) {
        res.push(n);
      }
    }
    out = res;
  }
  return out;
}

// ---------------------------------------------------------------- route summary

export function summarizeRoute(g, nodes) {
  const net = g.net;
  const coords = nodes.map((i) => [net.nodes[i][0], net.nodes[i][1]]);
  const legs = [];
  let unofficial = 0, motorized = 0;
  const unofficialWhy = new Set();
  const profile = [[0, net.nodes[nodes[0]]?.[2] ?? null]];
  const cum = [0];
  let len = 0;
  for (let k = 1; k < nodes.length; k++) {
    const a = nodes[k - 1], b = nodes[k];
    const d = haversine(net.nodes[a], net.nodes[b]);
    len += d;
    cum.push(len);
    profile.push([len, net.nodes[b][2]]);
    const eid = g.pairEdge.get(a < b ? `${a}-${b}` : `${b}-${a}`);
    const edge = eid !== undefined ? g.edgeById.get(eid) : null;
    if (edge?.u) { unofficial += d; unofficialWhy.add(edge.why || "Unofficial path"); }
    if (edge?.m) motorized += d;
    const name = (edge && edge.name) || "Unnamed connector";
    const lastLeg = legs[legs.length - 1];
    if (lastLeg && lastLeg.name === name) lastLeg.len += d;
    else legs.push({ name, len: d });
  }
  const { gain, loss } = gainLoss(profile.map((p) => p[1]));
  return { coords, cum, len, gain, loss, legs, profile, unofficial, unofficialWhy: [...unofficialWhy], motorized };
}

export function gainLoss(elevs, threshold = 4) {
  const v = elevs.filter((z) => z !== null && z !== undefined);
  let gain = 0, loss = 0;
  if (v.length < 2) return { gain, loss };
  let ref = v[0];
  for (const z of v.slice(1)) {
    const d = z - ref;
    if (d >= threshold) { gain += d; ref = z; }
    else if (d <= -threshold) { loss -= d; ref = z; }
  }
  return { gain, loss };
}

// ---------------------------------------------------------------- which segments did a track cover?

/**
 * For a recorded GPS track (or a planned route), work out how much of each trail
 * segment it covered. Segments are sampled every ~20 m; a sample counts when the
 * track passes within `tolerance` metres. Returns Map(edgeId -> fraction 0..1).
 */
export function coverage(g, track, { tolerance = 30, minFraction = 0 } = {}) {
  const net = g.net;
  const txy = track.map(g.proj);
  // index track segments in a grid
  const cell = Math.max(tolerance * 2, 50);
  const grid = new Map();
  for (let i = 1; i < txy.length; i++) {
    const a = txy[i - 1], b = txy[i];
    const x0 = Math.floor((Math.min(a[0], b[0]) - tolerance) / cell), x1 = Math.floor((Math.max(a[0], b[0]) + tolerance) / cell);
    const y0 = Math.floor((Math.min(a[1], b[1]) - tolerance) / cell), y1 = Math.floor((Math.max(a[1], b[1]) + tolerance) / cell);
    for (let x = x0; x <= x1; x++) for (let y = y0; y <= y1; y++) {
      const k = `${x},${y}`;
      let arr = grid.get(k);
      if (!arr) grid.set(k, (arr = []));
      arr.push(i);
    }
  }
  const near = (p) => {
    const arr = grid.get(`${Math.floor(p[0] / cell)},${Math.floor(p[1] / cell)}`);
    if (!arr) return false;
    for (const i of arr) if (pointSegDist(p, txy[i - 1], txy[i]).d <= tolerance) return true;
    return false;
  };
  const result = new Map();
  for (const e of net.edges) {
    const coords = e.nodes.map((i) => net.nodes[i]);
    // quick reject: skip segments whose endpoints and middle are all far from the track
    const pts = resample(coords.map((c) => [c[0], c[1]]), 20).map(g.proj);
    let hit = 0;
    for (const p of pts) if (near(p)) hit++;
    const f = hit / pts.length;
    if (f > minFraction) result.set(e.id, f);
  }
  return result;
}

// ---------------------------------------------------------------- live position on a route

// Where along `route` (from summarizeRoute) is the hiker? Returns metres along and off-route distance.
export function locateOnRoute(g, route, lonlat) {
  const p = g.proj(lonlat);
  const xy = route.coords.map(g.proj);
  let best = { d: Infinity, along: 0 };
  for (let i = 1; i < xy.length; i++) {
    const { d, t } = pointSegDist(p, xy[i - 1], xy[i]);
    if (d < best.d) best = { d, along: route.cum[i - 1] + t * (route.cum[i] - route.cum[i - 1]) };
  }
  return { offRoute: best.d, along: best.along, remaining: route.len - best.along };
}

// ---------------------------------------------------------------- GPX

export function parseGpx(text) {
  const pts = [];
  const re = /<(trkpt|rtept|wpt)\b[^>]*?\blat="([-\d.]+)"[^>]*?\blon="([-\d.]+)"|<(trkpt|rtept|wpt)\b[^>]*?\blon="([-\d.]+)"[^>]*?\blat="([-\d.]+)"/g;
  let m;
  while ((m = re.exec(text))) {
    if (m[1] === "wpt" || m[4] === "wpt") continue;
    if (m[2] !== undefined) pts.push([+m[3], +m[2]]);
    else pts.push([+m[5], +m[6]]);
  }
  return pts;
}

// Named waypoints (<wpt>) from a GPX file: [{ name, lon, lat }]
export function parseGpxWaypoints(text) {
  const out = [];
  const re = /<wpt\b([^>]*)>([\s\S]*?)<\/wpt>|<wpt\b([^>]*)\/>/g;
  const unesc = (s) => s.replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g, "$1").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&apos;/g, "'").replace(/&amp;/g, "&").trim();
  let m;
  while ((m = re.exec(text))) {
    const attrs = m[1] ?? m[3];
    const lat = /\blat="([-\d.]+)"/.exec(attrs), lon = /\blon="([-\d.]+)"/.exec(attrs);
    if (!lat || !lon) continue;
    const nm = m[2] && /<name>([\s\S]*?)<\/name>/.exec(m[2]);
    out.push({ name: nm ? unesc(nm[1]) : "Waypoint", lon: +lon[1], lat: +lat[1] });
  }
  return out;
}

export function toGpx(name, coords, elev = [], times = null) {
  const esc = (s) => s.replace(/[<&>"]/g, (c) => ({ "<": "&lt;", ">": "&gt;", "&": "&amp;", '"': "&quot;" }[c]));
  const pts = coords
    .map((c, i) => `    <trkpt lat="${c[1].toFixed(6)}" lon="${c[0].toFixed(6)}">${elev[i] != null ? `<ele>${elev[i]}</ele>` : ""}${times?.[i] != null ? `<time>${new Date(times[i]).toISOString()}</time>` : ""}</trkpt>`)
    .join("\n");
  return `<?xml version="1.0" encoding="UTF-8"?>
<gpx version="1.1" creator="Trail app" xmlns="http://www.topografix.com/GPX/1/1">
  <trk><name>${esc(name)}</name><trkseg>
${pts}
  </trkseg></trk>
</gpx>
`;
}

// ---------------------------------------------------------------- difficulty (Shenandoah National Park scale)

const FT = 3.28084, MI = 1609.344;

/**
 * Shenandoah NP's published formula: sqrt(elevation gain in ft x 2 x distance in miles),
 * mapped to the park's five descriptors. Source: nps.gov/shen "How to Determine Hiking Difficulty".
 */
export function npsDifficulty(gainM, lenM) {
  const gainFt = gainM * FT, miles = lenM / MI;
  const score = Math.sqrt(Math.max(0, gainFt * 2 * miles));
  const label = score < 50 ? "Easiest" : score < 100 ? "Moderate" : score < 150 ? "Moderately Strenuous"
    : score < 200 ? "Strenuous" : "Very Strenuous";
  return { score, label, level: [50, 100, 150, 200].filter((x) => score >= x).length };
}

/**
 * Steepest sustained section of a profile ([[dist m, ele m]...]): the highest average
 * grade over any stretch of at least `window` metres. The NPS formula misses short,
 * steep trails, so this is shown alongside it.
 */
export function steepest(profile, window = 300) {
  const p = profile.filter((x) => x[1] !== null && x[1] !== undefined);
  let best = { grade: 0, at: 0, len: 0 };
  let j = 0;
  for (let i = 0; i < p.length; i++) {
    while (j < p.length && p[j][0] - p[i][0] < window) j++;
    if (j >= p.length) break;
    const run = p[j][0] - p[i][0];
    const grade = Math.abs(p[j][1] - p[i][1]) / run;
    if (grade > Math.abs(best.grade)) best = { grade: (p[j][1] - p[i][1]) / run, at: p[i][0], len: run };
  }
  return best;
}

// ---------------------------------------------------------------- personal pace model

/**
 * Moving time (minutes) = a*km + b*(climb per 100 m) + c*(descent per 100 m).
 * Starts from standard hiking rules (2.5 mph on the flat, ~10 min per 100 m of climbing)
 * and shifts toward your own numbers as you record hikes (ridge regression toward that prior).
 */
export const PACE_PRIOR = { a: 14.9, b: 9.8, c: 2.0 };

// Elevation for any point: the nearest trail point's elevation (within 60 m), else null.
export function eleAt(g, lonlat) {
  const n = nearbyNodes(g, lonlat, 60)[0];
  return n ? g.net.nodes[n.i][2] : null;
}

/**
 * Split a timed track into ~500 m chunks of [km, climb/100m, descent/100m, moving minutes].
 * Pauses (speed under ~0.7 km/h between fixes) don't count as moving time.
 */
export function chunkTrack(g, coords, times, chunkM = 500) {
  const chunks = [];
  if (!times || times.length !== coords.length || coords.length < 2) return chunks;
  const eles = coords.map((c) => eleAt(g, c));
  let dist = 0, secs = 0, elevs = [eles[0]];
  for (let i = 1; i < coords.length; i++) {
    const d = haversine(coords[i - 1], coords[i]);
    if (times[i] == null || times[i - 1] == null) {
      // a stretch with no timestamps (filled in along the trail after the screen was locked):
      // drop the current piece, so the gap never counts toward pace
      dist = 0; secs = 0; elevs = [eles[i]];
      continue;
    }
    const dt = (times[i] - times[i - 1]) / 1000;
    if (dt <= 0) continue;
    if (d / dt >= 0.2) { dist += d; secs += dt; }      // moving (slower than ~0.7 km/h counts as stopped)
    elevs.push(eles[i]);
    if (dist >= chunkM || i === coords.length - 1) {
      const known = elevs.filter((z) => z !== null);
      if (dist > 100 && secs > 30 && known.length >= 2 && known.length >= elevs.length * 0.6) {
        const { gain, loss } = gainLoss(known, 2);
        const kmh = dist / 1000 / (secs / 3600);
        if (kmh < 9) chunks.push([dist / 1000, gain / 100, loss / 100, secs / 60]);   // skip car rides etc.
      }
      dist = 0; secs = 0; elevs = [eles[i]];
    }
  }
  return chunks;
}

/**
 * Fit the pace model, then drop chunks the fit explains badly (GPS glitches, a point
 * snapped to the wrong trail, a long unlogged break) and fit again.
 */
export function fitPace(chunks, prior = PACE_PRIOR, lambda = 1) {
  let m = fitPaceOnce(chunks, prior, lambda);
  if (chunks.length < 6) return m;
  const res = chunks.map(([km, up, down, min]) => Math.abs(min - predictMinutes(m, km * 1000, up * 100, down * 100)));
  const sorted = res.slice().sort((a, b) => a - b);
  const mad = sorted[Math.floor(sorted.length / 2)];
  const keep = chunks.filter((c, i) => res[i] <= Math.max(4, 4 * mad));
  m = fitPaceOnce(keep, prior, lambda);
  m.dropped = chunks.length - keep.length;
  return m;
}

// Solve the 3x3 system for (X'X + L) t = X'y + L t0, with L = lambda * I.
function fitPaceOnce(chunks, prior, lambda) {
  const t0 = [prior.a, prior.b, prior.c];
  const A = [[lambda, 0, 0], [0, lambda, 0], [0, 0, lambda]];
  const r = t0.map((v) => v * lambda);
  for (const [km, up, down, min, w = 1] of chunks) {   // optional 5th value: weight (recent hikes count more)
    const x = [km, up, down];
    for (let i = 0; i < 3; i++) {
      r[i] += w * x[i] * min;
      for (let j = 0; j < 3; j++) A[i][j] += w * x[i] * x[j];
    }
  }
  const t = solve3(A, r);
  return {
    a: Math.max(t[0], 6), b: Math.max(t[1], 2), c: Math.max(t[2], 0),
    km: chunks.reduce((s, c) => s + c[0], 0), chunks: chunks.length,
  };
}

function solve3(A, b) {
  const M = A.map((row, i) => [...row, b[i]]);
  for (let c = 0; c < 3; c++) {
    let p = c;
    for (let r = c + 1; r < 3; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < 3; r++) {
      if (r === c) continue;
      const f = M[r][c] / M[c][c];
      for (let k = c; k < 4; k++) M[r][k] -= f * M[c][k];
    }
  }
  return [M[0][3] / M[0][0], M[1][3] / M[1][1], M[2][3] / M[2][2]];
}

export function predictMinutes(model, lenM, gainM, lossM) {
  const m = model || PACE_PRIOR;
  return m.a * (lenM / 1000) + m.b * (gainM / 100) + m.c * (lossM / 100);
}

// ---------------------------------------------------------------- sunrise / sunset (NOAA approximation)

export function sunTimes(date, lat, lon) {
  const rad = Math.PI / 180;
  const day = Math.floor((Date.UTC(date.getFullYear(), date.getMonth(), date.getDate()) - Date.UTC(2000, 0, 1, 12)) / 864e5) + 1;
  const n = day - lon / 360;
  const M = (357.5291 + 0.98560028 * n) % 360;
  const C = 1.9148 * Math.sin(M * rad) + 0.02 * Math.sin(2 * M * rad) + 0.0003 * Math.sin(3 * M * rad);
  const L = (M + C + 180 + 102.9372) % 360;
  const transit = 2451545 + n + 0.0053 * Math.sin(M * rad) - 0.0069 * Math.sin(2 * L * rad);
  const dec = Math.asin(Math.sin(L * rad) * Math.sin(23.44 * rad));
  const cosH = (Math.sin(-0.833 * rad) - Math.sin(lat * rad) * Math.sin(dec)) / (Math.cos(lat * rad) * Math.cos(dec));
  if (cosH > 1 || cosH < -1) return null;
  const H = Math.acos(cosH) / rad;
  const jd = (j) => new Date((j - 2440587.5) * 864e5);
  return { sunrise: jd(transit - H / 360), sunset: jd(transit + H / 360) };
}

// GPX track with timestamps: { coords: [[lon,lat]...], times: [ms...] or null }
export function parseGpxTrack(text) {
  const coords = [], times = [];
  const re = /<(trkpt|rtept)\b([^>]*?)(\/>|>([\s\S]*?)<\/\1>)/g;
  let m, timed = 0;
  while ((m = re.exec(text))) {
    const lat = /\blat="([-\d.]+)"/.exec(m[2]), lon = /\blon="([-\d.]+)"/.exec(m[2]);
    if (!lat || !lon) continue;
    coords.push([+lon[1], +lat[1]]);
    const t = m[4] && /<time>([^<]+)<\/time>/.exec(m[4]);
    const ms = t ? Date.parse(t[1]) : NaN;
    if (!isNaN(ms)) timed++;
    times.push(isNaN(ms) ? null : ms);
  }
  // keep timestamps if most points have them (untimed stretches are skipped for pace)
  return { coords, times: coords.length && timed >= coords.length * 0.8 ? times : null };
}

/**
 * How far off predictions usually are, as a spread on the log scale (0.15 ~ ±15%).
 * ratios = actual / predicted moving time for past hikes. Blends with a default
 * ±15% until there are several hikes, so the range never gets falsely narrow.
 */
export function paceSpread(ratios, prior = 0.15, priorWeight = 2) {
  const logs = ratios.filter((r) => r > 0).map(Math.log);
  const ss = logs.reduce((s, x) => s + x * x, 0);
  return Math.sqrt((ss + priorWeight * prior * prior) / (logs.length + priorWeight));
}

// 80% range around a prediction: [low, high] minutes.
export function predictRange(minutes, spread) {
  const k = 1.28 * spread;
  return [minutes * Math.exp(-k), minutes * Math.exp(k)];
}

/**
 * Join two recorded points across a gap (screen was locked) along the trails, if
 * both are on or near a trail and the trail route is plausible. Returns the
 * trail coordinates between them, or null to leave a straight line.
 */
export function fillGap(g, from, to) {
  const a = nearbyNodes(g, from, 60)[0], b = nearbyNodes(g, to, 60)[0];
  if (!a || !b || a.i === b.i) return null;
  const straight = haversine(from, to);
  const was = g.avoid;
  g.avoid = false;   // you may really have walked an unofficial path
  try {
    const sp = shortestPath(g, a.i, b.i, straight * 3 + 800);
    if (!sp || sp.dist > straight * 3 + 800) return null;
    return sp.nodes.map((i) => [g.net.nodes[i][0], g.net.nodes[i][1]]);
  } finally { g.avoid = was; }
}

// Compass bearing in degrees (0 = north) from a to b.
export function bearing(a, b) {
  const rad = Math.PI / 180;
  const y = Math.sin((b[0] - a[0]) * rad) * Math.cos(b[1] * rad);
  const x = Math.cos(a[1] * rad) * Math.sin(b[1] * rad) - Math.sin(a[1] * rad) * Math.cos(b[1] * rad) * Math.cos((b[0] - a[0]) * rad);
  return ((Math.atan2(y, x) / rad) + 360) % 360;
}

export function compassWord(deg) {
  return ["north", "northeast", "east", "southeast", "south", "southwest", "west", "northwest"][Math.round(deg / 45) % 8];
}

// Closest point on any trail (anywhere along a segment, not just at vertices): { point, dist, name, edgeId }
export function nearestOnTrail(g, lonlat, radius = 2000) {
  const near = nearbyNodes(g, lonlat, radius);
  if (!near.length) return null;
  const p = g.proj(lonlat);
  let best = null;
  const seen = new Set();
  for (const { i } of near.slice(0, 40)) {
    for (const [j, , eid] of g.adj[i]) {
      const key = i < j ? `${i}-${j}` : `${j}-${i}`;
      if (seen.has(key)) continue;
      seen.add(key);
      const r = pointSegDist(p, g.xy[i], g.xy[j]);
      if (!best || r.d < best.dist) {
        const A = g.net.nodes[i], B = g.net.nodes[j];
        best = { dist: r.d, point: [A[0] + r.t * (B[0] - A[0]), A[1] + r.t * (B[1] - A[1])], edgeId: eid, name: g.edgeById.get(eid).name };
      }
    }
  }
  return best;
}

/**
 * General effort rating for parks where Shenandoah's mountain formula doesn't fit
 * (flat forests, coastal parks). Every 800 ft of climbing counts like an extra mile
 * (the usual hiking rule of thumb: ~1 hour per 2,000 ft vs ~2.5 mph on the flat).
 * This is the app's own rating, not an official one.
 */
export function effortDifficulty(gainM, lenM) {
  const effortMi = lenM / MI + (gainM * FT) / 800;
  const level = [3, 6, 10, 15].filter((x) => effortMi >= x).length;
  return { score: effortMi, level, label: ["Easy", "Moderate", "Challenging", "Hard", "Very hard"][level] };
}
