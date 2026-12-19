import {
  buildGraph, matchTrace, routeNodes, pieceToPoint, pieceFromStroke, pieceFromSegment, pieceToClose, summarizeRoute, coverage,
  locateOnRoute, parseGpx, toGpx, edgeKey, gainLoss, haversine, lineLength,
  nearbyNodes, nearestByTrail, parseGpxWaypoints,
  npsDifficulty, steepest, chunkTrack, fitPace, predictMinutes, sunTimes, parseGpxTrack, eleAt,
  paceSpread, predictRange, fillGap, bearing, compassWord, nearestOnTrail,
  setPenalties, effortDifficulty,
} from "./graph.js";
import { NPS_API_KEY, NPS_PARK_CODE, PARK_CONDITIONS_URL, PARK_TEXT_ALERTS } from "./config.js";
import { PERMITS } from "./permits.js";

/* global maplibregl */

const STREET_STYLE = "https://tiles.openfreemap.org/styles/liberty";
const TOPO_TILES = "https://basemap.nationalmap.gov/arcgis/rest/services/USGSTopo/MapServer/tile/{z}/{y}/{x}";
const DONE_AT = 0.8;          // a segment counts as hiked when 80% of it was covered
const M_PER_MI = 1609.344, FT_PER_M = 3.28084;

const $ = (s) => document.querySelector(s);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const mi = (m) => (m / M_PER_MI).toFixed(m < 16093 ? 1 : 0);
const ft = (m) => Math.round(m * FT_PER_M).toLocaleString();
const today = () => new Date().toISOString().slice(0, 10);

let net, g, map;
let store = { done: {}, hikes: [], places: [], placeCats: null, offlinePark: null, offlineRoutes: [] };  // done: edgeKey -> date first hiked
let storeKey = "trailapp:v1";
let parkId = null;          // e.g. "shenandoah"; null = older single-park layout (data/network.json)
let parksIndex = [];        // data/parks.json
const PARK_KEY = "trailapp:park";
const meta = () => net?.meta || {};
const dataUrl = (id) => (id ? `data/${id}/network.json` : "data/network.json");
const tilesBase = () => (parkId ? `tiles/${parkId}/topo/` : "tiles/topo/");
const keyOf = new Map();                    // edge id -> stable key
const trailByName = new Map();
const state = {
  tab: "", filter: "all", sort: "name", search: "", selected: null,
  routeMode: "tap", pieces: [], route: null, routeNodes: null,
  placeSearch: "", placeSort: "near", selectedPlace: null, addingPlace: false, draftPlace: null,
  topo: false, watchId: null, here: null, recording: false, track: [], following: false,
};

// ------------------------------------------------------------------ storage

function load() {
  try { store = { done: {}, hikes: [], places: [], placeCats: null, offlinePark: null, offlineRoutes: [], ...JSON.parse(localStorage.getItem(storeKey) || "{}") }; } catch { /* first run */ }
}
function save() {
  try { localStorage.setItem(storeKey, JSON.stringify(store)); } catch { toast("Couldn't save progress in this browser."); }
}

// ------------------------------------------------------------------ helpers

let toastTimer;
function toast(msg, ms = 3500) {
  const t = $("#toast");
  t.textContent = msg;
  t.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => (t.hidden = true), ms);
}

function download(name, text, type = "application/octet-stream") {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([text], { type }));
  a.download = name;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
}

const isDone = (e) => !!store.done[keyOf.get(e.id)];

function trailProgress(t) {
  let doneLen = 0, latest = "";
  for (const id of t.edges) {
    const e = g.edgeById.get(id);
    const d = store.done[keyOf.get(id)];
    if (d) { doneLen += e.len; if (d > latest) latest = d; }
  }
  const frac = t.len ? doneLen / t.len : 0;
  return { frac, doneLen, complete: frac > 0.999, date: latest };
}

// Time estimates come from your own pace once you've recorded timed hikes (see graph.js fitPace),
// otherwise from standard rules: 2.5 mph on the flat plus ~30 min per 1,000 ft of climbing.
let paceModel = null;
let paceSpreadValue = 0.15;
const RECENCY_HALF_LIFE_DAYS = 180;   // a hike from 6 months ago counts half as much as today's
// Hikes from every park on this device: your pace is the same wherever you hike.
function allHikes() {
  const out = [...store.hikes];
  try {
    for (let i = 0; i < localStorage.length; i++) {
      const k = localStorage.key(i);
      if (!/^trailapp:v1:[^:]+$/.test(k) || k === storeKey) continue;
      out.push(...(JSON.parse(localStorage.getItem(k) || "{}").hikes || []));
    }
  } catch { /* storage unavailable */ }
  return out;
}
function refitPace() {
  const now = Date.now();
  const hikes = allHikes();
  const chunks = hikes.flatMap((h) => {
    const age = Math.max(0, (now - Date.parse(h.date || today())) / 864e5);
    const w = Math.pow(0.5, age / RECENCY_HALF_LIFE_DAYS);
    return (h.chunks || []).map((c) => [c[0], c[1], c[2], c[3], w]);
  });
  paceModel = chunks.length >= 3 ? fitPace(chunks) : null;
  // how far off the predictions have been on your hikes -> width of the time range
  const ratios = hikes.filter((h) => h.actual?.moving && h.actual.len > 500)
    .map((h) => h.actual.moving / predictMinutes(paceModel, h.actual.len, h.actual.gain, h.actual.loss));
  paceSpreadValue = paceSpread(ratios);
}
function timeRange(lenM, gainM, lossM) {
  const pred = predictMinutes(paceModel, lenM, gainM, lossM);
  const [lo, hi] = predictRange(pred, paceSpreadValue);
  return { pred, lo, hi };
}
const clock = (min) => `${Math.floor(min / 60)}:${String(Math.round(min % 60)).padStart(2, "0")}`.replace(/:60$/, ":59");
function fmtMin(min) {
  const hh = Math.floor(min / 60), mm = Math.round(min - hh * 60);
  return hh ? `${hh} h ${String(mm).padStart(2, "0")} min` : `${mm} min`;
}
function hikeTime(lenM, gainM, lossM = gainM) {
  const { lo, hi } = timeRange(lenM, gainM, lossM);
  return `${clock(lo)}–${clock(hi)} h`;
}

const NPS_URL = "https://www.nps.gov/shen/planyourvisit/how-to-determine-hiking-difficulty.htm";

// Which difficulty scale this park uses: Shenandoah's NPS formula (mountains) or the app's effort rating.
const usesNpsScale = () => (meta().difficulty || "shenandoah") === "shenandoah";
function parkDifficulty(gainM, lenM) {
  return usesNpsScale() ? { ...npsDifficulty(gainM, lenM), kind: "nps" } : { ...effortDifficulty(gainM, lenM), kind: "effort" };
}

// Park difficulty + steep-section warning + what it means for you.
function difficultyHtml(lenM, gainM, lossM, profile, note = "") {
  const d = parkDifficulty(gainM, lenM);
  const st = steepest(profile, 300);
  const g = Math.abs(st.grade);
  const steep = g >= 0.15
    ? `<div class="hint">⚠ Steep section: ${Math.round(g * 100)}% average grade for ${ft(st.len)} ft (${st.grade > 0 ? "climbing" : "descending"}).${d.level <= 1 ? " The park's formula can underrate short, steep hikes like this one." : ""}</div>`
    : "";
  const { pred, lo, hi } = timeRange(lenM, gainM, lossM);
  const past = allHikes().map((h) => h.actual?.moving).filter((x) => x > 0);
  let you = "";
  if (past.length >= 3) {
    const pct = Math.round((past.filter((x) => x < pred).length / past.length) * 100);
    you = pct >= 100 ? " · longer than any hike you've recorded" : pct <= 0 ? " · shorter than all your recorded hikes" : ` · harder than ${pct}% of your hikes`;
  }
  return `
    <div class="diff"><span class="pill lvl${d.level}">${d.label}</span>
      <span class="meta">${d.kind === "nps" ? `NPS rating ${Math.round(d.score)}` : `effort ${d.score.toFixed(1)} mi`}${note ? ` · ${esc(note)}` : ""}</span></div>
    <div class="hint">${d.kind === "nps"
      ? `Difficulty from the <a href="${NPS_URL}" target="_blank" rel="noopener">Shenandoah National Park scale</a> (√ of elevation gain in ft × 2 × miles).`
      : "The app's own effort rating, not an official one: distance plus climbing, where every 800 ft of climbing counts like an extra mile."}</div>
    ${steep}
    <div class="hint"><b>For you:</b> about ${fmtMin(pred)} of moving time, likely ${fmtMin(lo)} to ${fmtMin(hi)}${paceModel ? " (from your recorded pace)" : " (standard pace; record hikes to personalize)"}${you}.</div>`;
}

// Chain a trail's segments end to end so its elevation profile reads in order.
function trailProfile(t) {
  const edges = t.edges.map((id) => g.edgeById.get(id));
  const ends = new Map();
  for (const e of edges) for (const n of [e.nodes[0], e.nodes[e.nodes.length - 1]]) ends.set(n, (ends.get(n) || 0) + 1);
  const left = new Set(edges);
  const profile = [];
  let dist = 0;
  let cur = null;
  while (left.size) {
    let next = null, flip = false;
    if (cur !== null) {
      for (const e of left) {
        if (e.nodes[0] === cur) { next = e; break; }
        if (e.nodes[e.nodes.length - 1] === cur) { next = e; flip = true; break; }
      }
    }
    if (!next) { // start (or restart) at a loose end if there is one
      for (const e of left) {
        if (ends.get(e.nodes[0]) === 1) { next = e; break; }
        if (ends.get(e.nodes[e.nodes.length - 1]) === 1) { next = e; flip = true; break; }
      }
      if (!next) next = left.values().next().value;
    }
    left.delete(next);
    const ns = flip ? next.nodes.slice().reverse() : next.nodes;
    ns.forEach((n, i) => {
      if (i) dist += haversine(net.nodes[ns[i - 1]], net.nodes[n]);
      profile.push([dist, net.nodes[n][2]]);
    });
    cur = ns[ns.length - 1];
  }
  return profile;
}

function drawProfile(canvas, profile) {
  const pts = profile.filter((p) => p[1] !== null && p[1] !== undefined);
  const dpr = window.devicePixelRatio || 1;
  const w = canvas.clientWidth || 320, h = canvas.clientHeight || 110;
  canvas.width = w * dpr; canvas.height = h * dpr;
  const c = canvas.getContext("2d");
  c.scale(dpr, dpr);
  c.clearRect(0, 0, w, h);
  c.font = "11px system-ui";
  c.fillStyle = "#66706a";
  if (pts.length < 2) { c.fillText("No elevation data", 8, h / 2); return; }
  const maxD = pts[pts.length - 1][0] || 1;
  let lo = Infinity, hi = -Infinity;
  for (const p of pts) { lo = Math.min(lo, p[1]); hi = Math.max(hi, p[1]); }
  if (hi - lo < 20) { hi += 10; lo -= 10; }
  const padL = 4, padR = 4, padT = 14, padB = 16;
  const x = (d) => padL + (d / maxD) * (w - padL - padR);
  const y = (z) => padT + (1 - (z - lo) / (hi - lo)) * (h - padT - padB);
  c.beginPath();
  c.moveTo(x(pts[0][0]), h - padB);
  for (const p of pts) c.lineTo(x(p[0]), y(p[1]));
  c.lineTo(x(maxD), h - padB);
  c.closePath();
  c.fillStyle = "rgba(47,107,79,.18)";
  c.fill();
  c.beginPath();
  pts.forEach((p, i) => (i ? c.lineTo(x(p[0]), y(p[1])) : c.moveTo(x(p[0]), y(p[1]))));
  c.strokeStyle = "#2f6b4f"; c.lineWidth = 1.6; c.stroke();
  c.fillStyle = "#66706a";
  c.fillText(`${ft(hi)} ft`, padL, 10);
  c.fillText(`${ft(lo)} ft`, padL, h - 3);
  const end = `${mi(maxD)} mi`;
  c.fillText(end, w - padR - c.measureText(end).width, h - 3);
}

// ------------------------------------------------------------------ map

function trailsGeoJSON() {
  return {
    type: "FeatureCollection",
    features: net.edges.map((e) => ({
      type: "Feature",
      properties: { id: e.id, name: e.r ? "" : e.name || "", done: isDone(e) ? 1 : 0, named: e.name && !e.r ? 1 : 0, u: e.u ? 1 : 0, why: e.why || "", m: e.m ? 1 : 0 },
      geometry: { type: "LineString", coordinates: e.nodes.map((i) => [net.nodes[i][0], net.nodes[i][1]]) },
    })),
  };
}
const line = (coords) => ({ type: "Feature", properties: {}, geometry: { type: "LineString", coordinates: coords } });
const fc = (features = []) => ({ type: "FeatureCollection", features });
const setData = (id, data) => map.getSource(id)?.setData(data);

async function initMap() {
  let style;
  try {
    if (!navigator.onLine) throw new Error("offline");
    const ctl = new AbortController();
    const t = setTimeout(() => ctl.abort(), 5000);
    const r = await fetch(STREET_STYLE, { signal: ctl.signal });
    clearTimeout(t);
    if (!r.ok) throw new Error(r.status);
    style = await r.json();
    state.streetOk = true;
  } catch { // offline or blocked: plain background, and the topo map goes on below
    style = { version: 8, sources: {}, layers: [{ id: "bg", type: "background", paint: { "background-color": "#eef0e8" } }] };
    state.streetOk = false;
  }
  const b = net.bbox;
  map = new maplibregl.Map({
    container: "map", style,
    bounds: [[b[0], b[1]], [b[2], b[3]]], fitBoundsOptions: { padding: 30 },
    attributionControl: { compact: true },
  });
  window._map = map; // handy in the browser console
  window._state = state;
  map.addControl(new maplibregl.ScaleControl({ unit: "imperial" }), "bottom-left");
  await new Promise((res) => map.on("load", res));

  // topo map: from this app's own tiles when they've been built (works offline), else from USGS online
  const tm = tileManifest;
  map.addSource("topo", tm
    ? { type: "raster", tiles: [new URL(`${tilesBase()}{z}/{x}/{y}.png`, location.href).href.replace(/%7B/g, "{").replace(/%7D/g, "}")],
        tileSize: 256, minzoom: tm.minzoom, maxzoom: tm.maxzoom, bounds: tm.bounds, attribution: tm.attribution }
    : { type: "raster", tiles: [TOPO_TILES], tileSize: 256, maxzoom: 16, attribution: "USGS The National Map" });
  map.addLayer({ id: "topo", type: "raster", source: "topo", layout: { visibility: "none" } });
  if (!state.streetOk) setTopo(true);

  map.addSource("saved-area", { type: "geojson", data: fc() });
  map.addLayer({ id: "saved-area", type: "fill", source: "saved-area", paint: { "fill-color": "#2e8b57", "fill-opacity": 0.16 } });
  map.addSource("trails", { type: "geojson", data: trailsGeoJSON(), attribution: "Trails © OpenStreetMap contributors" });
  const width = ["interpolate", ["linear"], ["zoom"], 9, 1, 13, 2.5, 16, 4.5];
  map.addLayer({ id: "trails-casing", type: "line", source: "trails", layout: { "line-cap": "round", "line-join": "round" },
    paint: { "line-color": "#fff", "line-opacity": 0.8, "line-width": ["interpolate", ["linear"], ["zoom"], 9, 2, 13, 4.5, 16, 7.5] } });
  map.addLayer({ id: "trails-unofficial", type: "line", source: "trails", filter: ["==", ["get", "u"], 1],
    layout: { "line-join": "round" },
    paint: { "line-color": ["case", ["==", ["get", "done"], 1], "#2e8b57", "#8b5e3c"], "line-width": width, "line-dasharray": [1.5, 1.5], "line-opacity": 0.9 } });
  map.addLayer({ id: "trails", type: "line", source: "trails", filter: ["!=", ["get", "u"], 1], layout: { "line-cap": "round", "line-join": "round" },
    paint: {
      "line-color": ["case", ["==", ["get", "done"], 1], "#2e8b57", ["==", ["get", "m"], 1], "#7c5a2b", ["==", ["get", "named"], 1], "#c0592b", "#9a8f80"],
      "line-width": width,
    } });
  map.addLayer({ id: "trail-selected", type: "line", source: "trails", filter: ["==", ["get", "name"], "\u0000"],
    layout: { "line-cap": "round", "line-join": "round" },
    paint: { "line-color": "#f5b301", "line-width": ["interpolate", ["linear"], ["zoom"], 9, 4, 13, 7, 16, 10], "line-opacity": 0.75 } });
  // wide invisible line so trails are easy to tap
  map.addLayer({ id: "trails-hit", type: "line", source: "trails", paint: { "line-color": "#000", "line-opacity": 0, "line-width": 22 } });
  if (map.getStyle().glyphs) map.addLayer({ id: "trail-labels", type: "symbol", source: "trails", minzoom: 12, filter: ["==", ["get", "named"], 1],
    layout: { "symbol-placement": "line", "text-field": ["get", "name"], "text-size": 11, "text-font": ["Noto Sans Regular"] },
    paint: { "text-color": "#3b2a1a", "text-halo-color": "#fff", "text-halo-width": 1.5 } });

  for (const [id, color, w] of [["track", "#7c3aed", 3], ["route", "#2563eb", 5], ["draw", "#111", 3]]) {
    map.addSource(id, { type: "geojson", data: fc() });
    map.addLayer({ id, type: "line", source: id, layout: { "line-cap": "round", "line-join": "round" },
      paint: { "line-color": color, "line-width": w, "line-opacity": id === "draw" ? 0.6 : 0.85 } });
  }
  map.addSource("points", { type: "geojson", data: fc() });
  map.addLayer({ id: "points", type: "circle", source: "points",
    paint: { "circle-radius": 6, "circle-color": ["match", ["get", "kind"], "start", "#16a34a", "end", "#dc2626", "#fff"], "circle-stroke-color": "#fff", "circle-stroke-width": 2.5 } });
  map.addSource("trailheads", { type: "geojson", data: fc(net.trailheads.map((t) => ({ type: "Feature", properties: { name: t.name }, geometry: { type: "Point", coordinates: [t.lon, t.lat] } }))) });
  map.addLayer({ id: "trailheads", type: "circle", source: "trailheads", minzoom: 10,
    paint: { "circle-radius": 5, "circle-color": "#1f2a24", "circle-stroke-color": "#fff", "circle-stroke-width": 1.5 } });
  for (const [cat, c] of Object.entries(CATS)) map.addImage(`poi-${cat}`, makeIcon(c.icon, c.color), { pixelRatio: 2 });
  map.addSource("pois", { type: "geojson", data: placesGeoJSON() });
  map.addLayer({ id: "pois", type: "symbol", source: "pois", minzoom: 9, filter: placeFilter(),
    layout: {
      "icon-image": ["concat", "poi-", ["get", "cat"]],
      "icon-size": ["interpolate", ["linear"], ["zoom"], 9, 0.55, 13, 0.8, 16, 1],
      "icon-allow-overlap": ["step", ["zoom"], false, 14, true],
      "symbol-sort-key": ["get", "rank"],
      ...(map.getStyle().glyphs ? {
        "text-field": ["step", ["zoom"], "", 12, ["get", "name"]], "text-size": 11, "text-offset": [0, 1.4],
        "text-anchor": "top", "text-optional": true, "text-font": ["Noto Sans Regular"],
      } : {}),
    },
    paint: { "text-color": "#1f2a24", "text-halo-color": "#fff", "text-halo-width": 1.5 } });
  map.addSource("guide", { type: "geojson", data: fc() });
  map.addLayer({ id: "guide", type: "line", source: "guide",
    paint: { "line-color": "#db2777", "line-width": 3, "line-dasharray": [1, 1.5] } });
  map.addImage("me-arrow", makeArrow(), { pixelRatio: 2 });
  map.addSource("here", { type: "geojson", data: fc() });
  map.addLayer({ id: "here-arrow", type: "symbol", source: "here", filter: [">=", ["get", "heading"], 0],
    layout: { "icon-image": "me-arrow", "icon-rotate": ["get", "heading"], "icon-rotation-alignment": "map", "icon-allow-overlap": true, "icon-ignore-placement": true } });
  map.addLayer({ id: "here", type: "circle", source: "here",
    paint: { "circle-radius": 8, "circle-color": "#1d9bf0", "circle-stroke-color": "#fff", "circle-stroke-width": 3 } });

  map.on("click", onMapClick);
  map.on("mouseenter", "trails-hit", () => { if (!drawingMode()) map.getCanvas().style.cursor = "pointer"; });
  map.on("mouseleave", "trails-hit", () => (map.getCanvas().style.cursor = ""));
  map.on("mouseenter", "pois", () => { if (!drawingMode()) map.getCanvas().style.cursor = "pointer"; });
  map.on("mouseleave", "pois", () => (map.getCanvas().style.cursor = ""));
  map.on("moveend", () => { if (state.tab === "places" && state.placeSort === "near" && !state.placeSearch) renderPlaceList(); });
  initDrawing();
}

function refreshTrailsLayer() { setData("trails", trailsGeoJSON()); }

function onMapClick(ev) {
  if (state.addingPlace) { startDraftPlace([ev.lngLat.lng, ev.lngLat.lat]); return; }
  const poi = map.getLayer("pois") && map.queryRenderedFeatures(ev.point, { layers: ["pois"] })[0];
  if (state.tab === "route") {
    if (state.routeMode === "tap") {
      const pl = poi && placeById.get(poi.properties.id);
      addPiece(pieceToPoint(g, state.pieces, pl ? [pl.lon, pl.lat] : [ev.lngLat.lng, ev.lngLat.lat]));
    }
    if (state.routeMode === "segment") {
      const hit = map.queryRenderedFeatures(ev.point, { layers: ["trails-hit"] })[0];
      if (hit) addPiece(pieceFromSegment(g, state.pieces, hit.properties.id));
      else toast("Tap right on a trail to add that section.");
    }
    return;
  }
  if (poi) { showTab("places"); selectPlace(poi.properties.id, false); return; }
  const hits = map.queryRenderedFeatures(ev.point, { layers: ["trails-hit"] });
  const named = hits.find((f) => f.properties.name);
  const unoff = hits.find((f) => f.properties.u === 1);
  if (unoff && !named) { toast(`Unofficial path: ${unoff.properties.why || "not a maintained trail"}.`); return; }
  if (named) { showTab("trails"); selectTrail(named.properties.name, false); }
  else if (map.getLayer("trailheads")) {
    const th = map.queryRenderedFeatures(ev.point, { layers: ["trailheads"] })[0];
    if (th) toast(th.properties.name);
  }
}

// ------------------------------------------------------------------ trails tab

function renderTrailList() {
  const q = state.search.trim().toLowerCase();
  let rows = net.trails.map((t) => ({ t, p: trailProgress(t) }));
  if (q) rows = rows.filter((r) => r.t.name.toLowerCase().includes(q));
  if (state.filter === "done") rows = rows.filter((r) => r.p.complete);
  if (state.filter === "todo") rows = rows.filter((r) => r.p.frac === 0);
  if (state.filter === "partial") rows = rows.filter((r) => r.p.frac > 0 && !r.p.complete);
  if (state.sort === "len") rows.sort((a, b) => b.t.len - a.t.len);
  else if (state.sort === "gain") rows.sort((a, b) => b.t.gain - a.t.gain);
  else rows.sort((a, b) => a.t.name.localeCompare(b.t.name));
  $("#trail-list").innerHTML = rows.length
    ? rows.map(({ t, p }) => `
      <li data-name="${esc(t.name)}">
        <span class="check">${p.complete ? "✓" : ""}</span>
        <span class="name">${esc(t.name)}</span>
        ${p.frac > 0 && !p.complete ? `<span class="pct" title="${Math.round(p.frac * 100)}%"><i style="width:${p.frac * 100}%"></i></span>` : ""}
        <span class="meta">${mi(t.len)} mi</span>
      </li>`).join("")
    : `<li class="hint">No trails match.</li>`;
}

function selectTrail(name, zoom = true) {
  state.selected = name;
  map.setFilter("trail-selected", ["==", ["get", "name"], name ?? "\u0000"]);
  const box = $("#trail-detail");
  if (!name) { box.innerHTML = ""; return; }
  const t = trailByName.get(name);
  const p = trailProgress(t);
  const profile = trailProfile(t);
  const gl = gainLoss(profile.map((x) => x[1]));
  box.innerHTML = `
    <div class="card">
      <h2>${esc(name)}</h2>
      <div class="nums">
        <div><b>${mi(t.len)} mi</b>one way</div>
        <div><b>${ft(gl.gain)} ft</b>gain</div>
        <div><b>${ft(gl.loss)} ft</b>loss</div>
        <div><b>${Math.round(p.frac * 100)}%</b>hiked</div>
      </div>
      <canvas class="profile"></canvas>
      ${difficultyHtml(t.len, Math.max(gl.gain, gl.loss), Math.min(gl.gain, gl.loss), profile, "one way, uphill direction")}
      ${sharedUseHtml(t.edges)}
      ${permitHtml(permitsFor(t.edges))}
      ${alertsHtml(alertsFor([t.name]))}
      ${t.edges.some((id) => g.edgeById.get(id).u) ? `<div class="alert">⚠ Parts of this are unofficial paths: ${esc([...new Set(t.edges.map((id) => g.edgeById.get(id).why).filter(Boolean))].join("; "))}.</div>` : ""}
      <div class="hint">${p.complete ? `Completed ${esc(p.date)}` : p.frac > 0 ? `${mi(p.doneLen)} of ${mi(t.len)} mi hiked` : "Not hiked yet"}</div>
      ${placesOnTrail(name)}
      <div class="row">
        <button class="primary" data-act="${p.complete ? "undo" : "done"}">${p.complete ? "Mark not done" : "Mark done"}</button>
        <button data-act="weather">Weather here</button>
        <button data-act="close">Close</button>
      </div>
    </div>`;
  drawProfile(box.querySelector("canvas"), profile);
  box.querySelectorAll("[data-place]").forEach((el) => el.addEventListener("click", () => { showTab("places"); selectPlace(el.dataset.place); }));
  if (zoom) {
    const bb = new maplibregl.LngLatBounds();
    for (const id of t.edges) for (const n of g.edgeById.get(id).nodes) bb.extend([net.nodes[n][0], net.nodes[n][1]]);
    map.fitBounds(bb, { padding: 60, maxZoom: 15 });
  }
  box.scrollIntoView({ block: "nearest" });
}

function trailCenter(t) {
  const e = g.edgeById.get(t.edges[Math.floor(t.edges.length / 2)]);
  const n = net.nodes[e.nodes[Math.floor(e.nodes.length / 2)]];
  return [n[0], n[1]];
}

function setTrailDone(t, done) {
  for (const id of t.edges) {
    const k = keyOf.get(id);
    if (done) store.done[k] = store.done[k] || today();
    else delete store.done[k];
  }
  save();
  refreshAll();
}

function refreshAll() {
  refreshTrailsLayer();
  renderTrailList();
  renderProgress();
  if (state.selected) selectTrail(state.selected, false);
}


// ------------------------------------------------------------------ places (landmarks)

const CATS = {
  summit: { label: "Summits", icon: "⛰️", color: "#7c4a1e" },
  waterfall: { label: "Waterfalls", icon: "🌊", color: "#0e7490" },
  view: { label: "Views", icon: "📷", color: "#6d28d9" },
  camp: { label: "Camping & shelters", icon: "⛺", color: "#15803d" },
  water: { label: "Water", icon: "💧", color: "#2563eb" },
  trailhead: { label: "Parking & trailheads", icon: "🅿️", color: "#334155" },
  history: { label: "History", icon: "🏛️", color: "#a16207" },
  facilities: { label: "Picnic, restrooms & more", icon: "🚻", color: "#64748b" },
  mine: { label: "My places", icon: "⭐", color: "#db2777" },
};
const DEFAULT_CATS = ["summit", "waterfall", "view", "camp", "water", "trailhead", "mine"];
const RANK = { mine: 0, summit: 1, waterfall: 2, view: 3, camp: 4, water: 5, history: 6, trailhead: 7, facilities: 8 };
let allPlaces = [];
const placeById = new Map();
const placeAccess = new Map();   // id -> { node, dist, trail }
let parkingNodes = new Map();    // graph node -> parking place

function makeIcon(icon, color) {
  const s = 64, c = document.createElement("canvas");
  c.width = c.height = s;
  const x = c.getContext("2d");
  x.beginPath(); x.arc(s / 2, s / 2, 27, 0, Math.PI * 2);
  x.fillStyle = "#fff"; x.fill();
  x.lineWidth = 5; x.strokeStyle = color; x.stroke();
  x.font = "30px 'Apple Color Emoji','Segoe UI Emoji','Noto Color Emoji',sans-serif";
  x.textAlign = "center"; x.textBaseline = "middle";
  x.fillText(icon, s / 2, s / 2 + 2);
  return x.getImageData(0, 0, s, s);
}

function visibleCats() { return store.placeCats || DEFAULT_CATS; }
function placeFilter() { return ["in", ["get", "cat"], ["literal", visibleCats()]]; }

// Which trail is a place on (or near), and which graph node do you walk to?
function computeAccess(p) {
  const near = nearbyNodes(g, [p.lon, p.lat], 400);
  if (!near.length) return { node: null, dist: Infinity, trail: "" };
  const { i, d } = near[0];
  const named = g.adj[i].map((a) => g.edgeById.get(a[2]).name).find((n) => n) || "";
  return { node: i, dist: d, trail: named };
}

function buildPlaces() {
  allPlaces = [
    ...(net.pois || []).map((p, k) => ({ ...p, id: `o${k}` })),
    ...store.places.map((p) => ({ ...p, cat: "mine" })),
  ];
  placeById.clear();
  placeAccess.clear();
  parkingNodes = new Map();
  for (const p of allPlaces) {
    placeById.set(p.id, p);
    const a = computeAccess(p);
    placeAccess.set(p.id, a);
    if (p.cat === "trailhead" && a.node !== null && a.dist < 300 && !parkingNodes.has(a.node)) parkingNodes.set(a.node, p);
  }
}

function placesGeoJSON() {
  return fc(allPlaces.map((p) => ({
    type: "Feature",
    properties: { id: p.id, cat: p.cat, name: p.name, rank: RANK[p.cat] ?? 9 },
    geometry: { type: "Point", coordinates: [p.lon, p.lat] },
  })));
}

function refreshPlaces() {
  buildPlaces();
  setData("pois", placesGeoJSON());
  if (map?.getLayer("pois")) map.setFilter("pois", placeFilter());
  renderPlaceCats();
  renderPlaceList();
}

function placesOnTrail(name) {
  const list = allPlaces.filter((p) => placeAccess.get(p.id).trail === name && placeAccess.get(p.id).dist < 150 && p.cat !== "facilities");
  if (!list.length) return "";
  list.sort((a, b) => (RANK[a.cat] ?? 9) - (RANK[b.cat] ?? 9) || a.name.localeCompare(b.name));
  return `<div class="hint" style="margin-top:8px">Along this trail:</div><div class="placechips">${
    list.slice(0, 12).map((p) => `<button data-place="${esc(p.id)}">${CATS[p.cat].icon} ${esc(p.name)}</button>`).join("")}</div>`;
}

function renderPlaceCats() {
  const on = new Set(visibleCats());
  const counts = {};
  for (const p of allPlaces) counts[p.cat] = (counts[p.cat] || 0) + 1;
  $("#place-cats").innerHTML = Object.entries(CATS)
    .filter(([cat]) => counts[cat] || cat === "mine")
    .map(([cat, c]) => `<button data-cat="${cat}" class="${on.has(cat) ? "active" : ""}">${c.icon} ${c.label} <span class="meta">${counts[cat] || 0}</span></button>`)
    .join("");
}

function placeLine(p) {
  const a = placeAccess.get(p.id);
  if (a.node === null) return "No mapped trail within ¼ mile";
  if (a.dist < 40) return a.trail ? `On ${a.trail}` : "On a trail";
  return `${ft(a.dist)} ft off ${a.trail || "the nearest trail"}`;
}

function renderPlaceList() {
  const q = state.placeSearch.trim().toLowerCase();
  const on = new Set(visibleCats());
  let rows = allPlaces.filter((p) => (q ? p.name.toLowerCase().includes(q) : on.has(p.cat)));
  if (state.placeSort === "near" && map) {
    const c = map.getCenter();
    const here = [c.lng, c.lat];
    rows = rows.map((p) => ({ p, d: haversine(here, [p.lon, p.lat]) })).sort((a, b) => a.d - b.d).map((r) => r.p);
  } else if (state.placeSort === "ele") {
    rows.sort((a, b) => (b.ele ?? -1e9) - (a.ele ?? -1e9));
  } else rows.sort((a, b) => a.name.localeCompare(b.name));
  const total = rows.length;
  rows = rows.slice(0, 150);
  $("#place-list").innerHTML = rows.length
    ? rows.map((p) => `
      <li data-place="${esc(p.id)}">
        <span class="check">${CATS[p.cat].icon}</span>
        <span class="name">${esc(p.name)}<br><span class="meta">${esc(placeLine(p))}</span></span>
        <span class="meta">${p.ele != null ? `${ft(p.ele)} ft` : ""}</span>
      </li>`).join("") + (total > rows.length ? `<li class="hint">Showing ${rows.length} of ${total}. Search or zoom to narrow it down.</li>` : "")
    : `<li class="hint">${allPlaces.length ? "No places match." : "No places in your data yet. Run the data script again to download them."}</li>`;
}

function selectPlace(id, zoom = true) {
  state.selectedPlace = id;
  const box = $("#place-detail");
  const p = placeById.get(id);
  if (!p) { box.innerHTML = ""; return; }
  const a = placeAccess.get(id);
  const extra = [p.type && `Type: ${p.type}`, p.capacity && `Capacity: ${p.capacity}`, p.fee && `Fee: ${p.fee}`,
    p.drinking_water && `Drinking water: ${p.drinking_water}`, p.description, p.note].filter(Boolean);
  const canRoute = a.node !== null && p.cat !== "trailhead" && parkingNodes.size;
  box.innerHTML = `
    <div class="card">
      <h2>${CATS[p.cat].icon} ${esc(p.name)}</h2>
      <div class="hint">${esc(CATS[p.cat].label)}${p.ele != null ? ` · ${ft(p.ele)} ft` : ""}</div>
      <div class="hint">${esc(placeLine(p))}</div>
      ${extra.map((x) => `<div class="hint">${esc(x)}</div>`).join("")}
      ${p.website ? `<div class="hint"><a href="${esc(p.website)}" target="_blank" rel="noopener">Website</a></div>` : ""}
      <div class="row">
        ${canRoute ? `<button class="primary" data-act="from-parking">Route from nearest parking</button>` : ""}
        ${a.node !== null ? `<button data-act="add">Add to my route</button>` : ""}
        <button data-act="weather">Weather here</button>
        ${p.cat === "mine" ? `<button data-act="delete" class="danger">Delete</button>` : ""}
        <button data-act="close">Close</button>
      </div>
    </div>`;
  if (zoom) map.easeTo({ center: [p.lon, p.lat], zoom: Math.max(map.getZoom(), 14) });
  box.scrollIntoView({ block: "nearest" });
}

function routeFromParking(p) {
  const a = placeAccess.get(p.id);
  const r = nearestByTrail(g, a.node, new Set(parkingNodes.keys()));
  if (!r) return toast("No parking lot connects to this place by trail.");
  const lot = parkingNodes.get(r.target);
  state.pieces = [r.nodes]; // already parking -> place
  rebuildRoute();
  showTab("route");
  const bb = new maplibregl.LngLatBounds();
  state.route?.coords.forEach((c) => bb.extend(c));
  bb.extend([p.lon, p.lat]);
  map.fitBounds(bb, { padding: 60, maxZoom: 15 });
  toast(`From ${lot.name}: ${mi(r.dist)} mi one way. Tap “Close loop” to add the walk back.`, 6000);
}

function startDraftPlace(lonlat) {
  state.addingPlace = false;
  $("#add-place-hint").hidden = true;
  $("#btn-add-place").classList.remove("on");
  showTab("places");
  $("#place-detail").innerHTML = `
    <div class="card">
      <h2>⭐ New place</h2>
      <input id="draft-name" type="search" placeholder="Name (e.g. Good swimming hole)" style="margin:6px 0">
      <input id="draft-note" type="search" placeholder="Note (optional)" style="margin:6px 0">
      <div class="row">
        <button class="primary" data-act="save-draft">Save place</button>
        <button data-act="close">Cancel</button>
      </div>
    </div>`;
  state.draftPlace = lonlat;
  setTimeout(() => $("#draft-name")?.focus(), 50);
}

function saveDraftPlace() {
  const [lon, lat] = state.draftPlace;
  const name = $("#draft-name").value.trim() || "My place";
  const note = $("#draft-note").value.trim();
  const near = nearbyNodes(g, [lon, lat], 100)[0];
  const place = { id: `m${Date.now()}`, name, lon: +lon.toFixed(6), lat: +lat.toFixed(6), ele: near ? net.nodes[near.i][2] : null, ...(note ? { note } : {}) };
  store.places.push(place);
  if (!visibleCats().includes("mine")) store.placeCats = [...visibleCats(), "mine"];
  save();
  refreshPlaces();
  selectPlace(place.id, false);
}

// ------------------------------------------------------------------ route tab

const drawingMode = () => state.tab === "route" && state.routeMode === "draw";

function updateRouteHint() {
  $("#route-hint").textContent = HINTS[state.routeMode];
  document.body.classList.toggle("drawing", drawingMode());
  if (map) {
    if (drawingMode()) { map.dragPan.disable(); map.touchZoomRotate.disableRotation(); }
    else map.dragPan.enable();
  }
}

const HINTS = {
  tap: "Tap where you want to start, then each place you want to go. The route follows the trails between taps.",
  draw: "Drag your finger (or mouse) roughly along the trails. Each stroke adds onto the route. Zoom in for a tighter match; use two fingers to move the map.",
  segment: "Tap trail sections one at a time to add them. Sections that don't touch are joined by the shortest trail between them.",
};

// Add one piece (tap, stroke or segment) to the custom route.
function addPiece(r) {
  if (r.error) { toast(r.error); return false; }
  if (r.flipFirst) state.pieces[0] = state.pieces[0].slice().reverse();
  state.pieces.push(r.piece);
  rebuildRoute();
  return true;
}

function rebuildRoute() {
  const nodes = routeNodes(state.pieces);
  const pt = (i, kind) => ({ type: "Feature", properties: { kind }, geometry: { type: "Point", coordinates: [net.nodes[i][0], net.nodes[i][1]] } });
  setData("points", fc(nodes.length ? [pt(nodes[0], "start"), ...(nodes.length > 1 ? [pt(nodes[nodes.length - 1], "end")] : [])] : []));
  setRoute(nodes.length > 1 ? nodes : null);
}

function setRoute(nodes) {
  state.routeNodes = nodes;
  state.route = nodes ? summarizeRoute(g, nodes) : null;
  setData("route", state.route ? fc([line(state.route.coords)]) : fc());
  renderRoute();
  updateHud();
}

function renderRoute() {
  const box = $("#route-summary");
  const r = state.route;
  if (!r) { box.innerHTML = ""; return; }
  const isLoop = state.routeNodes.length > 2 && state.routeNodes[0] === state.routeNodes[state.routeNodes.length - 1];
  box.innerHTML = `
    <div class="card">
      <h2>${isLoop ? "Your loop" : "Your route"}</h2>
      <div class="nums">
        <div><b>${mi(r.len)} mi</b>distance</div>
        <div><b>${ft(r.gain)} ft</b>gain</div>
        <div><b>${ft(r.loss)} ft</b>loss</div>
        <div><b>${hikeTime(r.len, r.gain, r.loss)}</b>moving time</div>
      </div>
      <canvas class="profile"></canvas>
      ${difficultyHtml(r.len, r.gain, r.loss, r.profile)}
      ${permitHtml(permitsFor(routeEdgeIds(state.routeNodes)))}
      ${alertsHtml(alertsFor(routeTrailNames(r)))}
      ${r.motorized > 0 ? `<div class="alert">🏍 ${(r.motorized / M_PER_MI).toFixed(2)} mi on trails shared with ATVs or dirt bikes.</div>` : ""}
      ${r.unofficial > 0 ? `<div class="alert">⚠ ${(r.unofficial / M_PER_MI).toFixed(2)} mi on unofficial paths (${esc(r.unofficialWhy.join("; "))}). These aren't maintained trails and may be faint, closed or unsafe.</div>` : ""}
      <div class="hint" id="route-offline"></div>
      <ol class="legs">${r.legs.map((l) => `<li>${esc(l.name)} <span class="meta">${(l.len / M_PER_MI).toFixed(2)} mi</span></li>`).join("")}</ol>
      <div class="row">
        <button class="primary" data-act="precheck">Pre-hike check</button>
        <button data-act="hiked">I hiked this</button>
        ${isLoop ? "" : `<button data-act="close">Close loop</button>`}
        <button data-act="follow">${state.following ? "Stop following" : "Follow with GPS"}</button>
        <button data-act="save-offline">Save offline</button>
        <button data-act="gpx">Export GPX</button>
        <button data-act="weather">Weather</button>
      </div>
    </div>`;
  drawProfile(box.querySelector("canvas"), r.profile);
  $("#precheck").innerHTML = "";
  updateRouteOfflineLine();
}

function updateRouteOfflineLine() {
  const r = state.route;
  if (!r) return;
  routeMapSaved(r).then((ok) => {
    const el = $("#route-offline");
    if (!el || state.route !== r) return;
    el.innerHTML = ok === null ? "" : ok ? `<span class="ok">✓ Map for this route is saved on this device</span>` : "Map for this route isn't saved for offline use yet.";
  });
}

function initDrawing() {
  const el = map.getCanvasContainer();
  let pts = null, pointerId = null;
  const ll = (ev) => {
    const rect = el.getBoundingClientRect();
    const p = map.unproject([ev.clientX - rect.left, ev.clientY - rect.top]);
    return [p.lng, p.lat];
  };
  const active = new Set();
  el.addEventListener("pointerdown", (ev) => {
    active.add(ev.pointerId);
    if (!drawingMode()) return;
    if (active.size > 1) { pts = null; setData("draw", fc()); return; } // second finger: let the map pan/zoom
    pointerId = ev.pointerId;
    pts = [ll(ev)];
  });
  el.addEventListener("pointermove", (ev) => {
    if (!pts || ev.pointerId !== pointerId) return;
    pts.push(ll(ev));
    setData("draw", fc([line(pts)]));
  });
  const finish = (ev) => {
    active.delete(ev.pointerId);
    if (!pts || ev.pointerId !== pointerId) return;
    const trace = pts;
    pts = null;
    setData("draw", fc());
    if (trace.length < 3 || lineLength(trace) < 30) return;
    // a fingertip is ~28 px wide; convert that to metres at this zoom
    const c = map.getCenter();
    const mPerPx = (156543.03392 * Math.cos((c.lat * Math.PI) / 180)) / 2 ** map.getZoom() / (512 / 256);
    const tolerance = Math.min(Math.max(mPerPx * 28, 40), 600);
    const m = matchTrace(g, trace, { tolerance });
    if (m.error) return toast(m.error);
    if (addPiece(pieceFromStroke(g, state.pieces, m.nodes)) && m.skipped > m.samples / 3) toast("Parts of that line weren't near a trail, so they were skipped.");
  };
  el.addEventListener("pointerup", finish);
  el.addEventListener("pointercancel", finish);
}

// Distance, climb, moving time etc. for a recorded or imported track with timestamps.
function analyzeTrack(coords, times) {
  const eles = coords.map((c) => eleAt(g, c)).filter((z) => z !== null);
  const { gain, loss } = gainLoss(eles, 4);
  let moving = 0;
  if (times) for (let i = 1; i < coords.length; i++) {
    if (times[i] == null || times[i - 1] == null) continue;   // filled-in gap: no timing
    const dt = (times[i] - times[i - 1]) / 1000;
    if (dt > 0 && haversine(coords[i - 1], coords[i]) / dt >= 0.2) moving += dt;
  }
  return {
    len: lineLength(coords), gain, loss,
    moving: times ? moving / 60 : null,
    total: times ? (times.findLast((x) => x != null) - times.find((x) => x != null)) / 60000 : null,
  };
}

function markCovered(coords, label, tolerance, extra = {}) {
  const cov = coverage(g, coords, { tolerance });
  const before = new Set(net.trails.filter((t) => trailProgress(t).complete).map((t) => t.name));
  let segs = 0, len = 0;
  const touched = new Set();
  for (const [id, f] of cov) {
    if (f < DONE_AT) continue;
    const e = g.edgeById.get(id), k = keyOf.get(id);
    if (e.name) touched.add(e.name);
    if (!store.done[k]) { store.done[k] = today(); segs++; len += e.len; }
  }
  const newlyDone = net.trails.filter((t) => touched.has(t.name) && trailProgress(t).complete && !before.has(t.name)).map((t) => t.name);
  const entry = { date: extra.date || today(), name: label, len: lineLength(coords), trails: [...touched].sort(), newMiles: len };
  if (extra.times) {
    entry.actual = analyzeTrack(coords, extra.times);
    entry.chunks = chunkTrack(g, coords, extra.times).map((c) => c.map((x) => +x.toFixed(3)));
  }
  if (extra.plan) entry.plan = extra.plan;
  store.hikes.unshift(entry);
  save();
  refitPace();
  refreshAll();
  return { segs, len, touched: [...touched], newlyDone };
}

// ------------------------------------------------------------------ progress tab

function renderProgress() {
  const rows = net.trails.map((t) => ({ t, p: trailProgress(t) }));
  const done = rows.filter((r) => r.p.complete);
  const named = net.edges.filter((e) => e.name);
  const total = named.reduce((s, e) => s + e.len, 0);
  const hiked = named.filter(isDone).reduce((s, e) => s + e.len, 0);
  $("#progress-stats").innerHTML = `
    <div><b>${done.length} / ${rows.length}</b>trails completed</div>
    <div><b>${mi(hiked)} / ${mi(total)} mi</b>of named trail hiked</div>
    <div><b>${total ? Math.round((hiked / total) * 100) : 0}%</b>of the park</div>
    <div><b>${rows.filter((r) => r.p.frac > 0 && !r.p.complete).length}</b>in progress</div>`;
  done.sort((a, b) => (b.p.date || "").localeCompare(a.p.date || "") || a.t.name.localeCompare(b.t.name));
  $("#done-list").innerHTML = done.length
    ? done.map(({ t, p }) => `<li data-name="${esc(t.name)}"><span class="check">✓</span><span class="name">${esc(t.name)}</span><span class="meta">${mi(t.len)} mi · ${esc(p.date)}</span></li>`).join("")
    : `<li class="hint">Nothing yet. Mark a trail done, record a hike, or import a GPX.</li>`;
  $("#hike-log").innerHTML = store.hikes.length
    ? store.hikes.map((h) => `<li><span class="name">${esc(h.name)}<br><span class="meta">${esc((h.trails || []).join(", ") || "no named trails")}</span>${planVsActual(h)}</span><span class="meta">${mi(h.len)} mi · ${esc(h.date)}</span></li>`).join("")
    : `<li class="hint">No hikes logged.</li>`;
  renderPace();
}

function planVsActual(h) {
  const a = h.actual, p = h.plan;
  if (!a?.moving) return "";
  let s = `<br><span class="meta">${ft(a.gain)} ft climb · ${fmtMin(a.moving)} moving${a.total > a.moving + 5 ? ` (${fmtMin(a.total)} total)` : ""}</span>`;
  if (p?.pred) {
    const diff = Math.round(((a.moving - p.pred) / p.pred) * 100);
    s += `<br><span class="meta">Planned ${mi(p.len)} mi, ${fmtMin(p.pred)} → actual ${mi(a.len)} mi, ${fmtMin(a.moving)} (${diff >= 0 ? "+" : ""}${diff}%)</span>`;
  }
  return s;
}

function renderPace() {
  const box = $("#pace-card");
  const timed = store.hikes.filter((h) => h.chunks?.length);
  if (!paceModel) {
    box.innerHTML = `<div class="card"><b>Your pace</b><div class="hint">Record a hike (or import a GPX from your watch) and the app learns how fast you hike on the flat, uphill and downhill. Time estimates and "for you" difficulty then use your numbers. Until then it uses a standard 2.5 mph plus 30 min per 1,000 ft of climbing.</div></div>`;
    return;
  }
  const m = paceModel;
  const mph = 60 / (m.a * 1.609344);
  const upPer1000 = m.b * 3.048, downPer1000 = m.c * 3.048;
  const withActual = store.hikes.filter((h) => h.actual?.moving && h.actual.len > 500);
  const errs = withActual.map((h) => Math.abs(predictMinutes(m, h.actual.len, h.actual.gain, h.actual.loss) - h.actual.moving) / h.actual.moving);
  const errTxt = errs.length >= 2 ? `<div class="hint">On your past hikes these numbers predict moving time within about ±${Math.round((errs.reduce((a, b) => a + b, 0) / errs.length) * 100)}%.</div>` : "";
  const planned = store.hikes.filter((h) => h.plan?.pred && h.actual?.moving);
  const planTxt = planned.length ? `<div class="hint">Planned vs actual: on ${planned.length} planned hike${planned.length > 1 ? "s" : ""} you took ${(() => { const r = planned.reduce((s, h) => s + h.actual.moving / h.plan.pred, 0) / planned.length; return r >= 1 ? `${Math.round((r - 1) * 100)}% longer` : `${Math.round((1 - r) * 100)}% less time`; })()} than estimated.</div>` : "";
  box.innerHTML = `<div class="card"><b>Your pace</b>
    <div class="nums">
      <div><b>${mph.toFixed(1)} mph</b>on the flat</div>
      <div><b>+${Math.round(upPer1000)} min</b>per 1,000 ft up</div>
      <div><b>+${Math.round(downPer1000)} min</b>per 1,000 ft down</div>
    </div>
    <div class="hint">Learned from ${timed.length} timed hike${timed.length > 1 ? "s" : ""} (${(m.km / 1.609344).toFixed(1)} mi of moving data, stops excluded), blended with standard hiking rules until there's plenty of your own data. Recent hikes count more: one from 6 months ago counts half as much.</div>
    <div class="hint">Time estimates are shown as a range that covers about 8 in 10 hikes; it's currently ±${Math.round((Math.exp(1.28 * paceSpreadValue) - 1) * 100)}% and narrows as your hikes match the predictions.</div>
    ${errTxt}${planTxt}</div>`;
}

function reportMarked(res, what) {
  $("#import-result").innerHTML = `<div class="card"><b>${esc(what)}</b>
    <div class="hint">${res.segs ? `${res.segs} new segment${res.segs > 1 ? "s" : ""} (${mi(res.len)} mi) marked done.` : "No new segments: this ground was already marked, or the track wasn't on known trails."}
    ${res.touched.length ? `<br>Trails: ${esc(res.touched.sort().join(", "))}.` : ""}
    ${res.newlyDone.length ? `<br><b>Newly completed: ${esc(res.newlyDone.join(", "))}</b>` : ""}</div></div>`;
}

// ------------------------------------------------------------------ GPS

function startWatch() {
  if (state.watchId !== null) return true;
  if (!navigator.geolocation) { toast("This browser has no location support."); return false; }
  state.watchId = navigator.geolocation.watchPosition(onPosition, (err) => {
    if (err.code === 1) {   // permission denied: nothing more will come
      toast(window.isSecureContext ? "Location permission was denied." : "GPS needs https (or localhost).");
      stopWatch();
      return;
    }
    // weak signal or a timeout (trees, hollows): keep listening, a fix usually comes back
    state.gpsWeakSince = state.gpsWeakSince || Date.now();
    updateHud();
  }, { enableHighAccuracy: true, maximumAge: 5000, timeout: 30000 });
  $("#btn-locate").classList.add("on");
  return true;
}
function stopWatch() {
  if (state.watchId !== null) navigator.geolocation.clearWatch(state.watchId);
  state.watchId = null;
  state.here = null;
  state.guide = null;
  setData("here", fc());
  setData("guide", fc());
  $("#btn-locate").classList.remove("on");
  updateHud();
}
function onPosition(pos) {
  state.gpsWeakSince = null;
  const p = [pos.coords.longitude, pos.coords.latitude];
  const first = !state.here;
  state.here = p;
  // direction of travel from GPS, when moving and the compass isn't giving readings
  const h = pos.coords.heading;
  if (h != null && !isNaN(h) && (pos.coords.speed ?? 0) > 0.7 && Date.now() - (state.compassAt || 0) > 3000) {
    state.heading = h;
    state.headingAt = Date.now();
  }
  if (first) map.easeTo({ center: p, zoom: Math.max(map.getZoom(), 14) });
  if (state.recording && pos.coords.accuracy < 60) {
    const last = state.track[state.track.length - 1];
    const lastT = state.trackTimes[state.trackTimes.length - 1];
    const now = pos.timestamp || Date.now();
    if (!last || haversine(last, p) > 5) {
      // back after a pause in GPS (screen was locked): follow the trails across the gap
      if (last && lastT && now - lastT > 45000 && haversine(last, p) > 80) {
        const fill = fillGap(g, last, p);
        if (fill) {
          for (const c of fill) { state.track.push(c); state.trackTimes.push(null); }
          toast(`Filled in ${mi(lineLength([last, ...fill, p]))} mi along the trail while GPS was paused.`, 5000);
        }
      }
      state.track.push(p);
      state.trackTimes.push(now);
      setData("track", fc([line(state.track)]));
      saveRecording();
    }
  }
  drawHere();
}

// ---- compass
function onOrientation(e) {
  let h = null;
  if (typeof e.webkitCompassHeading === "number" && !isNaN(e.webkitCompassHeading)) h = e.webkitCompassHeading;  // iPhone
  else if (e.absolute && e.alpha != null) h = 360 - e.alpha;                                                      // Android
  if (h == null) return;
  const screenAngle = screen.orientation?.angle ?? window.orientation ?? 0;
  state.heading = (h + screenAngle + 360) % 360;
  state.headingAt = state.compassAt = Date.now();
  drawHere();
}
function enableCompass() {
  if (state.compassOn) return;
  state.compassOn = true;
  // Listen first: if the phone doesn't allow it, readings simply never arrive.
  window.addEventListener("ondeviceorientationabsolute" in window ? "deviceorientationabsolute" : "deviceorientation", onOrientation);
  // iPhone only sends compass readings after asking, and the ask must come from a tap.
  try {
    if (typeof DeviceOrientationEvent !== "undefined" && typeof DeviceOrientationEvent.requestPermission === "function") {
      DeviceOrientationEvent.requestPermission().catch(() => {});
    }
  } catch { /* not available */ }
}

function makeArrow() {
  const s = 96, c = document.createElement("canvas");
  c.width = c.height = s;
  const x = c.getContext("2d");
  const grad = x.createLinearGradient(s / 2, 4, s / 2, s / 2);
  grad.addColorStop(0, "rgba(29,155,240,0.85)");
  grad.addColorStop(1, "rgba(29,155,240,0.05)");
  x.beginPath();
  x.moveTo(s / 2, 4);                 // tip (north, before rotation)
  x.lineTo(s / 2 + 26, s / 2);
  x.lineTo(s / 2 - 26, s / 2);
  x.closePath();
  x.fillStyle = grad;
  x.fill();
  return x.getImageData(0, 0, s, s);
}

// Redraw the position dot/arrow and off-trail guidance (at most once per frame).
let herePending = false;
function drawHere() {
  if (herePending) return;
  herePending = true;
  requestAnimationFrame(() => {
    herePending = false;
    if (!state.here) { setData("here", fc()); setData("guide", fc()); updateHud(); return; }
    const fresh = state.heading != null && Date.now() - (state.headingAt || 0) < 15000;
    setData("here", fc([{ type: "Feature", properties: { heading: fresh ? state.heading : -1 }, geometry: { type: "Point", coordinates: state.here } }]));
    updateGuide();
    updateHud();
  });
}

function pointAlong(route, along) {
  const { coords, cum } = route;
  for (let i = 1; i < coords.length; i++) {
    if (cum[i] >= along) {
      const t = (along - cum[i - 1]) / ((cum[i] - cum[i - 1]) || 1);
      return [coords[i - 1][0] + t * (coords[i][0] - coords[i - 1][0]), coords[i - 1][1] + t * (coords[i][1] - coords[i - 1][1])];
    }
  }
  return coords[coords.length - 1];
}

// Off your route (when following one) or off any trail: where's the way back?
function updateGuide() {
  let target = null, dist = 0, label = "";
  if (state.following && state.route) {
    const loc = locateOnRoute(g, state.route, state.here);
    if (loc.offRoute > 50) { target = pointAlong(state.route, loc.along); dist = loc.offRoute; label = "Your route"; }
  } else {
    const n = nearestOnTrail(g, state.here, 3000);
    if (n && n.dist > 40) { target = n.point; dist = n.dist; label = n.name || "The nearest trail"; }
  }
  state.guide = target ? { dist, label, bearing: bearing(state.here, target) } : null;
  setData("guide", target ? fc([line([state.here, target])]) : fc());
}

function relativeWord(rel) {
  if (rel < 30 || rel > 330) return "ahead";
  if (rel < 70) return "ahead to your right";
  if (rel < 110) return "to your right";
  if (rel < 160) return "behind you to the right";
  if (rel < 200) return "behind you";
  if (rel < 250) return "behind you to the left";
  if (rel < 290) return "to your left";
  return "ahead to your left";
}
const fmtDist = (m) => (m < 160 ? `${ft(m)} ft` : `${(m / M_PER_MI).toFixed(m < 1609 ? 2 : 1)} mi`);
function updateHud() {
  const hud = $("#hud");
  const parts = [];
  if (state.recording) parts.push(`● Recording ${mi(lineLength(state.track))} mi`);
  if (state.gpsWeakSince && Date.now() - state.gpsWeakSince > 15000) parts.push("Weak GPS signal…");
  if (state.following && state.route) {
    if (state.here) {
      const loc = locateOnRoute(g, state.route, state.here);
      if (!state.guide) parts.push(`${(loc.along / M_PER_MI).toFixed(1)} mi in · ${(loc.remaining / M_PER_MI).toFixed(1)} mi to go`);
    } else parts.push("Waiting for GPS…");
  }
  if (state.here && state.guide) {
    const gd = state.guide;
    const fresh = state.heading != null && Date.now() - (state.headingAt || 0) < 15000;
    const rel = fresh ? (gd.bearing - state.heading + 360) % 360 : null;
    parts.push(`<b>Off ${gd.label === "Your route" ? "route" : "trail"}:</b> ${esc(gd.label)} is ${fmtDist(gd.dist)} ${compassWord(gd.bearing)}` +
      (rel != null ? ` <span class="rel-arrow" style="transform:rotate(${Math.round(rel)}deg)">↑</span> ${relativeWord(rel)}` : ""));
  }
  hud.hidden = !parts.length;
  hud.innerHTML = parts.map((x) => (x.includes("<") ? x : esc(x))).join("  |  ");
}

// The track in progress is saved on the device every few points, so a crash, a reload or the
// phone killing the page doesn't lose the hike. On the next open you can resume or save it.
const recKey = () => `${storeKey}:recording`;
let lastRecSave = 0;
function saveRecording(force = false) {
  if (!state.recording) return;
  if (!force && state.track.length % 5 !== 0 && Date.now() - lastRecSave < 20000) return;
  lastRecSave = Date.now();
  try {
    localStorage.setItem(recKey(), JSON.stringify({
      start: state.recStart, coords: state.track.map((c) => [+c[0].toFixed(6), +c[1].toFixed(6)]),
      times: state.trackTimes, plan: state.recPlan,
    }));
  } catch { /* storage full: the hike still continues in memory */ }
}
function loadUnfinished() {
  try { return JSON.parse(localStorage.getItem(recKey()) || "null"); } catch { return null; }
}
function clearRecording() { try { localStorage.removeItem(recKey()); } catch { /* ignore */ } }

function planOf(r) {
  const names = r.legs.map((l) => l.name).filter((n, i, a) => n !== "Unnamed connector" && a.indexOf(n) === i);
  return { name: names.join(" → ").slice(0, 80) || "Planned route", len: r.len, gain: r.gain, loss: r.loss, pred: predictMinutes(paceModel, r.len, r.gain, r.loss) };
}

function setRecordingUi(on) {
  const btn = $("#btn-record");
  btn.textContent = on ? "Stop and save hike" : "Record a hike";
  btn.classList.toggle("recording", on);
}

function startRecording(resume = null) {
  enableCompass();
  if (!startWatch()) return;
  state.recording = true;
  state.track = resume ? resume.coords : [];
  state.trackTimes = resume ? resume.times : [];
  state.recStart = resume ? resume.start : Date.now();
  state.recPlan = resume ? resume.plan : state.route ? planOf(state.route) : null;
  setRecordingUi(true);
  setData("track", fc(state.track.length > 1 ? [line(state.track)] : []));
  saveRecording(true);
  toast(resume ? "Recording resumed." : `Recording${state.recPlan ? ` (compared against your planned route)` : ""}. Keep the screen on; your track is saved as you go.`, 5000);
  updateHud();
}

function finishRecording(rec = null) {
  const coords = rec ? rec.coords : state.track, times = rec ? rec.times : state.trackTimes, plan = rec ? rec.plan : state.recPlan;
  state.recording = false;
  setRecordingUi(false);
  if (coords.length > 1) {
    const when = new Date(times[0] || Date.now());
    const res = markCovered(coords, plan?.name || `Hike ${when.toLocaleDateString()}`, 30,
      { times, plan, date: when.toISOString().slice(0, 10) });
    reportMarked(res, "Hike saved");
    download(`hike-${today()}.gpx`, toGpx(`Hike ${today()}`, coords, [], times), "application/gpx+xml");
  } else toast("No GPS points were recorded.");
  clearRecording();
  state.track = []; state.trackTimes = [];
  setData("track", fc());
  updateHud();
}

function toggleRecording() {
  if (!state.recording) startRecording();
  else finishRecording();
}

function offerUnfinished() {
  const rec = loadUnfinished();
  if (!rec?.coords?.length) return;
  showTab("progress");
  $("#import-result").innerHTML = `<div class="card"><b>Unfinished recording</b>
    <div class="hint">Started ${new Date(rec.start).toLocaleString()} · ${mi(lineLength(rec.coords))} mi · ${rec.coords.length} GPS points. The app closed before it was stopped.</div>
    <div class="row"><button class="primary" data-act="rec-resume">Resume recording</button>
    <button data-act="rec-save">Save it as is</button><button data-act="rec-discard" class="danger">Discard</button></div></div>`;
  $("#import-result").onclick = (ev) => {
    const act = ev.target.dataset.act;
    if (!act) return;
    $("#import-result").onclick = null;
    $("#import-result").innerHTML = "";
    if (act === "rec-resume") startRecording(rec);
    if (act === "rec-save") finishRecording(rec);
    if (act === "rec-discard") { clearRecording(); toast("Recording discarded."); }
  };
}

// ------------------------------------------------------------------ weather (US National Weather Service)

async function loadWeather(lonlat, label) {
  const box = $("#weather");
  $("#weather-where").textContent = `Forecast for ${label} (${lonlat[1].toFixed(3)}, ${lonlat[0].toFixed(3)})`;
  box.innerHTML = `<p class="hint">Loading…</p>`;
  try {
    const hdr = { headers: { Accept: "application/geo+json" } };
    const pt = await (await fetch(`https://api.weather.gov/points/${lonlat[1].toFixed(4)},${lonlat[0].toFixed(4)}`, hdr)).json();
    if (!pt.properties?.forecast) throw new Error(pt.detail || "No forecast for this point");
    const [fcst, alerts] = await Promise.all([
      fetch(pt.properties.forecast, hdr).then((r) => r.json()),
      fetch(`https://api.weather.gov/alerts/active?point=${lonlat[1].toFixed(4)},${lonlat[0].toFixed(4)}`, hdr).then((r) => r.json()).catch(() => null),
    ]);
    const periods = fcst.properties?.periods || [];
    if (!periods.length) throw new Error("The forecast came back empty. Try again in a minute.");
    const elev = fcst.properties?.elevation?.value;
    box.innerHTML =
      (alerts?.features || []).map((a) => `<div class="alert"><b>${esc(a.properties.event)}</b><br>${esc(a.properties.headline || "")}</div>`).join("") +
      (elev != null ? `<p class="hint">Forecast grid elevation: ${ft(elev)} ft. Expect it cooler and windier higher up.</p>` : "") +
      periods.slice(0, 8).map((p) => `
        <div class="period">
          ${p.icon ? `<img src="${esc(p.icon)}" alt="">` : ""}
          <div><b>${esc(p.name)} · ${esc(p.temperature)}°${esc(p.temperatureUnit)}</b>
          ${esc(p.shortForecast)}${p.probabilityOfPrecipitation?.value ? ` · ${esc(p.probabilityOfPrecipitation.value)}% precip` : ""}
          <br><span class="meta">Wind ${esc(p.windSpeed)} ${esc(p.windDirection)}</span></div>
        </div>`).join("") +
      `<p class="hint">Source: National Weather Service</p>`;
  } catch (ex) {
    box.innerHTML = `<p class="hint">Couldn't load the forecast (${esc(ex.message)}). The Weather Service API needs an internet connection and only covers the US.</p>`;
  }
}


// ------------------------------------------------------------------ offline maps

let tileManifest = null;   // tiles/topo/manifest.json: which tiles this site hosts and their sizes
let PARK_CACHE = "trail-tiles-park";   // becomes trail-tiles-park-<park id>
const routeCache = (id) => `trail-tiles-route-${id}`;
const offlineCapable = () => "serviceWorker" in navigator && "caches" in window && window.isSecureContext;
const mb = (b) => (b / 1e6 < 10 ? (b / 1e6).toFixed(1) : Math.round(b / 1e6)) + " MB";
const tileUrl = (k) => new URL(`${tilesBase()}${k}.png`, location.href).href;

function setTopo(on) {
  state.topo = on;
  if (!map?.getLayer("topo")) return;
  map.setLayoutProperty("topo", "visibility", on ? "visible" : "none");
  $("#btn-basemap").textContent = on ? "Street" : "Topo";
  // hide the street-map layers that sit under the topo layer
  for (const l of map.getStyle().layers) {
    if (l.id === "topo") break;
    if (l.type !== "background") map.setLayoutProperty(l.id, "visibility", on ? "none" : "visible");
  }
}

async function registerServiceWorker() {
  if (!offlineCapable()) return;
  try { await navigator.serviceWorker.register("sw.js"); } catch (ex) { console.warn("service worker:", ex); }
}

// Tiles (from the manifest) covering a corridor around a route.
function tilesForRoute(coords, corridor = 600) {
  const tm = tileManifest;
  const out = new Set();
  const pts = [];
  for (let i = 0; i < coords.length; i++) {
    if (i && haversine(coords[i - 1], coords[i]) > 120) {
      const n = Math.ceil(haversine(coords[i - 1], coords[i]) / 120);
      for (let k = 1; k < n; k++) pts.push([coords[i - 1][0] + (coords[i][0] - coords[i - 1][0]) * k / n, coords[i - 1][1] + (coords[i][1] - coords[i - 1][1]) * k / n]);
    }
    pts.push(coords[i]);
  }
  const tile = (lon, lat, z) => {
    const n = 2 ** z, s = Math.sin((lat * Math.PI) / 180);
    return [Math.floor(((lon + 180) / 360) * n), Math.floor((0.5 - Math.log((1 + s) / (1 - s)) / (4 * Math.PI)) * n)];
  };
  const box = (w, s, e, n, z) => {
    const [x0, y0] = tile(w, n, z), [x1, y1] = tile(e, s, z);
    for (let x = x0; x <= x1; x++) for (let y = y0; y <= y1; y++) {
      const k = `${z}/${x}/${y}`;
      if (tm.tiles[k] !== undefined) out.add(k);
    }
  };
  const lons = pts.map((p) => p[0]), lats = pts.map((p) => p[1]);
  for (let z = tm.minzoom; z <= Math.min(tm.fullzoom ?? 12, tm.maxzoom); z++) box(Math.min(...lons), Math.min(...lats), Math.max(...lons), Math.max(...lats), z);
  const dlat = corridor / 110574;
  for (let z = (tm.fullzoom ?? 12) + 1; z <= tm.maxzoom; z++) {
    for (const [lon, lat] of pts) {
      const dlon = corridor / (111320 * Math.cos((lat * Math.PI) / 180));
      box(lon - dlon, lat - dlat, lon + dlon, lat + dlat, z);
    }
  }
  return [...out];
}

// Save tiles into a cache on this device. Resumable: tiles already saved are skipped.
async function saveTiles(cacheName, keys, onProgress, signal) {
  const cache = await caches.open(cacheName);
  const queue = keys.slice();
  let done = 0, bytes = 0, failed = 0;
  const worker = async () => {
    while (queue.length && !signal?.aborted) {
      const k = queue.pop();
      const url = tileUrl(k);
      try {
        let res = await cache.match(url);
        if (!res) {
          res = await caches.match(url);            // maybe saved by the park download or another route
          if (res) await cache.put(url, res);
          else {
            const net = await fetch(url, { cache: "no-store" });
            if (!net.ok) throw new Error(net.status);
            await cache.put(url, net);
          }
        }
      } catch { failed++; }
      done++;
      bytes += tileManifest.tiles[k] || 0;
      if (done % 10 === 0 || done === keys.length) onProgress?.(done, bytes, failed);
    }
  };
  await Promise.all(Array.from({ length: 6 }, worker));
  return { done, bytes, failed, aborted: !!signal?.aborted };
}

async function askPersist() {
  try { if (navigator.storage?.persist) await navigator.storage.persist(); } catch { /* optional */ }
}

async function downloadPark() {
  if (state.dlAbort) return;
  if (!navigator.onLine) return toast("You need signal (or Wi-Fi) to download.");
  await askPersist();
  state.dlAbort = new AbortController();
  const keys = Object.keys(tileManifest.tiles);
  const box = $("#offline-park");
  box.innerHTML = `<div class="card"><b>Downloading park map…</b>
    <div class="progress"><i></i></div><div class="hint" id="dl-text">Starting</div>
    <div class="hint">Keep this screen open. You can stop and continue later.</div>
    <div class="row"><button data-act="cancel">Stop</button></div></div>`;
  const res = await saveTiles(PARK_CACHE, keys, (d, b, f) => {
    box.querySelector(".progress i").style.width = `${(d / keys.length) * 100}%`;
    $("#dl-text").textContent = `${d.toLocaleString()} of ${keys.length.toLocaleString()} map tiles · ${mb(b)}${f ? ` · ${f} failed` : ""}`;
  }, state.dlAbort.signal);
  state.dlAbort = null;
  if (!res.aborted && res.failed === 0) {
    store.offlinePark = { date: today(), tiles: keys.length, bytes: tileManifest.bytes, built: tileManifest.generated };
    save();
    refreshSavedArea();
    toast("Park map downloaded. It works with no signal now.");
  } else if (res.failed) {
    toast(`${res.failed} tiles didn't download. Tap Download again to finish.`);
  }
  renderOffline();
}

async function removePark(btn) {
  if (btn.dataset.armed !== "1") { btn.dataset.armed = "1"; btn.textContent = "Tap again to remove"; return; }
  await caches.delete(PARK_CACHE);
  store.offlinePark = null;
  save();
  refreshSavedArea();
  renderOffline();
  toast("Park map removed from this device.");
}

async function saveRouteOffline() {
  const r = state.route;
  if (!r) return;
  if (!offlineCapable()) return toast("Offline saving needs the app on https (or localhost).");
  if (!tileManifest) return toast("Offline maps aren't set up yet. See the Offline panel.");
  if (!navigator.onLine) return toast("You need signal (or Wi-Fi) to save a route.");
  await askPersist();
  const names = r.legs.map((l) => l.name).filter((n, i, a) => n !== "Unnamed connector" && a.indexOf(n) === i);
  const id = String(Date.now());
  const keys = tilesForRoute(r.coords);
  const entry = {
    id, date: today(), len: r.len, gain: r.gain,
    name: (names.join(" → ") || "Route").slice(0, 80),
    tiles: keys.length, bytes: keys.reduce((s, k) => s + (tileManifest.tiles[k] || 0), 0),
    pieces: state.pieces.map((p) => p.slice()), trailData: net.generated,
    coords: r.coords.map((c) => [+c[0].toFixed(5), +c[1].toFixed(5)]),
  };
  toast(`Saving route map (${keys.length} tiles, ${mb(entry.bytes)})…`, 60000);
  const res = await saveTiles(routeCache(id), keys);
  if (res.failed) {
    await caches.delete(routeCache(id));
    return toast(`${res.failed} map tiles didn't download, so the route wasn't saved. Try again with better signal.`);
  }
  store.offlineRoutes.unshift(entry);
  save();
  refreshSavedArea();
  if (state.route) renderRoute();
  toast(`Saved for offline: ${entry.name} (${mb(entry.bytes)}).`);
  if (state.tab === "offline") renderOffline();
}

function openSavedRoute(r) {
  showTab("route");
  if (r.trailData === net.generated) {
    state.pieces = r.pieces.map((p) => p.slice());
    rebuildRoute();
  } else {
    // trail data was rebuilt since: show the saved line, but routing details need re-planning
    state.pieces = [];
    setRoute(null);
    setData("route", fc([line(r.coords)]));
    toast("Your trail data was updated since this was saved: showing the saved line. Re-plan it to get the full route card.", 7000);
  }
  const bb = new maplibregl.LngLatBounds();
  r.coords.forEach((c) => bb.extend(c));
  map.fitBounds(bb, { padding: 60, maxZoom: 15 });
}

async function removeSavedRoute(r) {
  await caches.delete(routeCache(r.id));
  store.offlineRoutes = store.offlineRoutes.filter((x) => x.id !== r.id);
  save();
  refreshSavedArea();
  renderOffline();
}

async function renderOffline() {
  const park = $("#offline-park");
  if (state.dlAbort) return; // a download is drawing its own progress
  if (!offlineCapable()) {
    park.innerHTML = `<div class="card"><b>Offline needs a secure address.</b>
      <div class="hint">Phones only allow offline apps on https:// sites (or http://localhost on this computer). Put the web folder on a free host like Netlify or GitHub Pages, then open it from there.</div></div>`;
  } else if (!tileManifest) {
    park.innerHTML = `<div class="card"><b>Offline maps aren't set up yet.</b>
      <div class="hint">On your computer, in the project folder, run:</div>
      <pre style="white-space:pre-wrap;font-size:12px">python3 pipeline/build_park.py ${esc(parkId || "shenandoah")}</pre>
      <div class="hint">Then restart the app and refresh this page.</div></div>`;
  } else {
    const p = store.offlinePark;
    const have = p && (await caches.has(PARK_CACHE));
    const stale = have && p.built !== tileManifest.generated;
    park.innerHTML = have
      ? `<div class="card"><span class="ok">✓ Park map downloaded</span>
          <div class="hint">${esc(p.date)} · ${p.tiles.toLocaleString()} map tiles · ${mb(p.bytes)}</div>
          ${stale ? `<div class="hint">A newer map is on your site. Tap Update to get it.</div>` : ""}
          <div class="row">${stale ? `<button class="primary" data-act="dl-park">Update</button>` : ""}<button data-act="rm-park" class="danger">Remove</button></div></div>`
      : `<div class="card"><b>Topo map of the whole park</b>
          <div class="hint">${Object.keys(tileManifest.tiles).length.toLocaleString()} map tiles · about ${mb(tileManifest.bytes)}. Download on Wi-Fi if you can.</div>
          <div class="row"><button class="primary" data-act="dl-park">Download park map</button></div></div>`;
  }
  $("#offline-routes").innerHTML = store.offlineRoutes.length
    ? store.offlineRoutes.map((r) => `
      <li><span class="name">${esc(r.name)}<br><span class="meta">${mi(r.len)} mi · ${ft(r.gain)} ft gain · ${mb(r.bytes)} · ${esc(r.date)}</span></span>
        <button data-act="open" data-id="${esc(r.id)}">Open</button>
        <button data-act="rm" data-id="${esc(r.id)}" class="danger">✕</button></li>`).join("")
    : `<li class="hint">No saved routes yet.</li>`;
  $("#show-saved").checked = !!store.showSaved;
  const inst = window.matchMedia?.("(display-mode: standalone)").matches || navigator.standalone;
  $("#offline-install").innerHTML = inst ? "" :
    `<b>On your phone:</b> add this page to your home screen first (Share → Add to Home Screen on iPhone, ⋮ → Install app on Android), then download from the home-screen app. On iPhone the home-screen app keeps its own separate storage.`;
  try {
    const est = await navigator.storage?.estimate?.();
    if (est) $("#offline-storage").textContent = `Using ${mb(est.usage || 0)} of storage on this device.`;
  } catch { /* optional */ }
}


// ------------------------------------------------------------------ saved-area overlay + pre-hike check

// true = every map tile for the route is saved on this device, false = not all, null = offline maps not set up
async function routeMapSaved(r) {
  if (!tileManifest || !("caches" in window)) return null;
  const keys = tilesForRoute(r.coords);
  for (const k of keys) if (!(await caches.match(tileUrl(k)))) return false;
  return keys.length > 0;
}

function tileSquare(k) {
  const [z, x, y] = k.split("/").map(Number);
  const n = 2 ** z;
  const lon = (xx) => (xx / n) * 360 - 180;
  const lat = (yy) => (Math.atan(Math.sinh(Math.PI * (1 - (2 * yy) / n))) * 180) / Math.PI;
  return [[lon(x), lat(y)], [lon(x + 1), lat(y)], [lon(x + 1), lat(y + 1)], [lon(x), lat(y + 1)], [lon(x), lat(y)]];
}

async function refreshSavedArea() {
  updateRouteOfflineLine();
  if (!map?.getSource("saved-area")) return;
  if (!store.showSaved || !tileManifest) { setData("saved-area", fc()); return; }
  const z = tileManifest.maxzoom;
  const keys = new Set();
  if (store.offlinePark && (await caches.has(PARK_CACHE))) {
    for (const k of Object.keys(tileManifest.tiles)) if (k.startsWith(`${z}/`)) keys.add(k);
  }
  for (const r of store.offlineRoutes) for (const k of tilesForRoute(r.coords)) if (k.startsWith(`${z}/`)) keys.add(k);
  setData("saved-area", fc([...keys].map((k) => ({ type: "Feature", properties: {}, geometry: { type: "Polygon", coordinates: [tileSquare(k)] } }))));
}

async function renderPrecheck() {
  const r = state.route;
  const box = $("#precheck");
  if (!r) { box.innerHTML = ""; return; }
  box.innerHTML = `<div class="card"><b>Pre-hike check</b><div class="hint">Checking…</div></div>`;
  const items = [];   // [status: ok|warn|bad, text]
  // 1. map saved
  const saved = await routeMapSaved(r);
  if (saved === null) items.push(["warn", tileManifest ? "Offline maps need https or localhost." : `Offline maps aren't set up for this park yet (run build_park.py ${esc(parkId || "")} on your computer).`]);
  else if (saved) items.push(["ok", "The map for this route is saved on this device."]);
  else items.push(["bad", `The map for this route isn't saved. Tap <b>Save offline</b> while you have signal.`]);
  // 2. app + trail data available offline
  let appOffline = false;
  try { appOffline = !!navigator.serviceWorker?.controller && !!(await caches.match(new URL(dataUrl(parkId), location.href).href)); } catch { /* no caches */ }
  items.push(appOffline ? ["ok", "The app and trail data will open without signal."] : ["warn", "The app isn't saved for offline use on this device yet (open it once over https)."]);
  const standalone = window.matchMedia?.("(display-mode: standalone)").matches || navigator.standalone;
  if (!standalone) items.push(["warn", "On your phone, open this from the home-screen icon. On iPhone, saved maps live inside the home-screen app, not Safari."]);
  // 3. location permission
  try {
    const perm = await navigator.permissions?.query({ name: "geolocation" });
    if (perm?.state === "granted") items.push(["ok", "Location access is allowed."]);
    else if (perm?.state === "denied") items.push(["bad", "Location access is blocked. Allow it in your browser/phone settings or GPS won't work."]);
    else items.push(["warn", "Tap ◎ once now to allow location access, so you aren't asked on the trail."]);
  } catch { items.push(["warn", "Tap ◎ once now to make sure location access is allowed."]); }
  // 4. daylight
  const start = r.coords[0];
  const sun = sunTimes(new Date(), start[1], start[0]);
  const tr = timeRange(r.len, r.gain, r.loss);
  const withBreaks = tr.hi * 1.25;   // plan daylight around the slow end of your range
  if (sun) {
    const latest = new Date(sun.sunset.getTime() - (withBreaks + 30) * 60000);
    const t = (d) => d.toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
    const now = new Date();
    const txt = `Allow up to ${fmtMin(withBreaks)} including breaks (most likely ${fmtMin(tr.pred * 1.25)}). Sunset today is ${t(sun.sunset)}; start by ${t(latest)} to finish half an hour before dark.`;
    items.push(now > latest && now < sun.sunset ? ["bad", `If you start now you'll finish after dark. ${txt}`] : ["ok", txt]);
  }
  // 5. route warnings
  const d = parkDifficulty(r.gain, r.len);
  items.push([d.level >= 3 ? "warn" : "ok", d.kind === "nps" ? `Park difficulty: <b>${d.label}</b> (NPS rating ${Math.round(d.score)}).` : `Effort: <b>${d.label}</b> (like ${d.score.toFixed(1)} flat miles).`]);
  if (r.motorized > 0) items.push(["warn", `${(r.motorized / M_PER_MI).toFixed(2)} mi of this route is on trails shared with ATVs or dirt bikes.`]);
  if (meta().hunting_note) items.push(["warn", esc(meta().hunting_note)]);
  if (r.unofficial > 0) items.push(["bad", `${(r.unofficial / M_PER_MI).toFixed(2)} mi of this route is on unofficial paths.`]);
  // permits
  for (const pm of permitsFor(routeEdgeIds(state.routeNodes))) {
    items.push(inSeason(pm)
      ? ["bad", `Ticket needed today: <b>${esc(pm.name)}</b>. ${esc(pm.note)} <a href="${pm.url}" target="_blank" rel="noopener">Get tickets</a>`]
      : ["ok", `${esc(pm.name)}: not required today (only ${esc(pm.season)}).`]);
  }
  // park alerts
  const routeAlerts = alertsFor(routeTrailNames(r));
  if (routeAlerts.length) {
    for (const a of routeAlerts) items.push([alertLevel(a) === "bad" ? "bad" : "warn", `Park alert on your route: <b>${esc(a.title)}</b> ${a.url ? `<a href="${esc(a.url)}" target="_blank" rel="noopener">More</a>` : ""}`]);
  } else if (parkAlerts?.items?.length) {
    items.push(["warn", `${parkAlerts.items.length} park alert${parkAlerts.items.length > 1 ? "s" : ""} right now; none name your trails. Skim them in Conditions.`]);
  } else if (!npsAlerts()) {
    items.push(["warn", `Check the official alerts and closure orders before you go: <a href="${esc(meta().conditions_url || "#")}" target="_blank" rel="noopener">${esc(net.park)} alerts</a>.`]);
  } else if (parkAlerts) {
    items.push(["ok", `No park alerts (checked ${new Date(parkAlerts.fetched).toLocaleString([], { month: "short", day: "numeric", hour: "numeric", minute: "2-digit" })}).`]);
  } else {
    items.push(["warn", `Couldn't check park alerts. ${esc(PARK_TEXT_ALERTS)}`]);
  }
  // 6. battery
  try {
    const b = await navigator.getBattery?.();
    if (b) items.push(b.level < 0.5 && !b.charging ? ["warn", `Battery is at ${Math.round(b.level * 100)}%. GPS with the screen on uses a lot; bring a battery pack.`] : ["ok", `Battery ${Math.round(b.level * 100)}%.`]);
  } catch { /* not available on iPhone */ }
  items.push(["warn", "Recording stops if the screen locks in a web app. Keep the screen on, or record on your watch and import the GPX after."]);
  const icon = { ok: "✓", warn: "!", bad: "✕" };
  box.innerHTML = `<div class="card"><b>Pre-hike check</b>
    <ul class="checks">${items.map(([st, txt]) => `<li class="${st}"><span>${icon[st]}</span><div>${txt}</div></li>`).join("")}</ul>
    <div class="row">
      ${navigator.onLine ? `<button data-pc="weather">Check the forecast</button>` : ""}
      <button data-pc="share">Copy trip plan to send someone</button>
    </div></div>`;
  box.onclick = async (ev) => {
    const act = ev.target.dataset.pc;
    if (act === "weather") { showTab("weather"); loadWeather(start, "the trailhead"); }
    if (act === "share") {
      const plan = planOf(r);
      const text = `Hiking plan: ${plan.name}${net.park ? ` (${net.park})` : ""}\n${mi(r.len)} mi, ${ft(r.gain)} ft climb (${d.label}${d.kind === "nps" ? " on the Shenandoah NPS scale" : ""})\n` +
        `Expected about ${fmtMin(withBreaks)} with breaks.\nStart: ${start[1].toFixed(5)}, ${start[0].toFixed(5)} (https://maps.google.com/?q=${start[1].toFixed(5)},${start[0].toFixed(5)})\n` +
        `If you haven't heard from me by ____, ${meta().emergency || "call 911 or Shenandoah's emergency line: (800) 732-0911"}.`;
      try { await navigator.clipboard.writeText(text); toast("Trip plan copied. Paste it into a text to someone."); }
      catch { toast("Couldn't copy here. Select and copy it from the box below."); box.insertAdjacentHTML("beforeend", `<pre style="white-space:pre-wrap;font-size:12px">${esc(text)}</pre>`); }
    }
  };
}


// ------------------------------------------------------------------ permits & park alerts

const permitOfEdge = new Map();   // edge id -> permit
function buildPermits() {
  for (const pm of PERMITS) {
    if ((pm.park || "shenandoah") !== (parkId || "shenandoah")) continue;
    for (const e of net.edges) {
      if (!e.name || !pm.trails.test(e.name)) continue;
      if (e.nodes.some((i) => haversine(net.nodes[i], pm.near) <= pm.radiusKm * 1000)) permitOfEdge.set(e.id, pm);
    }
  }
}
const inSeason = (pm, d = new Date()) => pm.months.includes(d.getMonth() + 1);
function permitsFor(edgeIds) {
  const out = new Set();
  for (const id of edgeIds || []) if (permitOfEdge.has(id)) out.add(permitOfEdge.get(id));
  return [...out];
}
function routeEdgeIds(nodes) {
  const ids = new Set();
  for (let k = 1; k < (nodes?.length || 0); k++) {
    const a = nodes[k - 1], b = nodes[k];
    const id = g.pairEdge.get(a < b ? `${a}-${b}` : `${b}-${a}`);
    if (id !== undefined) ids.add(id);
  }
  return [...ids];
}
const routeTrailNames = (r) => [...new Set(r.legs.map((l) => l.name).filter((n) => n !== "Unnamed connector"))];
function permitHtml(list) {
  return list.map((pm) => inSeason(pm)
    ? `<div class="alert">🎫 <b>${esc(pm.name)} required</b> (${esc(pm.season)}). ${esc(pm.note)} <a href="${pm.url}" target="_blank" rel="noopener">Get tickets</a></div>`
    : `<div class="alert info">🎫 ${esc(pm.name)}: not needed today, but required ${esc(pm.season)}.</div>`).join("");
}

// Park alerts from the National Park Service API, saved on the device so they show offline too.
let parkAlerts = null;   // { fetched, items: [{title, description, category, url, date}] }
const alertsKey = () => `${storeKey}:alerts`;
const alertLinks = new Map();   // trail name -> [alert]
function alertLevel(a) {
  const c = (a.category || "").toLowerCase();
  return c.includes("closure") || c.includes("danger") ? "bad" : c.includes("caution") ? "warn" : "info";
}
// Park Service parks have a live alerts feed; other parks link to their official alerts page.
const npsAlerts = () => (meta().agency || "nps") === "nps" && !!(meta().nps_code || !net.meta);
async function loadAlerts(force = false) {
  if (!npsAlerts()) { parkAlerts = null; renderAlerts(); return; }
  try { parkAlerts = JSON.parse(localStorage.getItem(alertsKey()) || "null"); } catch { parkAlerts = null; }
  const fresh = parkAlerts && Date.now() - parkAlerts.fetched < 3600e3;
  if ((force || !fresh) && navigator.onLine) {
    const ctl = new AbortController();
    const timer = setTimeout(() => ctl.abort(), 8000);
    try {
      const url = `https://developer.nps.gov/api/v1/alerts?parkCode=${encodeURIComponent(meta().nps_code || NPS_PARK_CODE)}&limit=50&api_key=${encodeURIComponent(NPS_API_KEY)}`;
      const r = await fetch(url, { signal: ctl.signal });
      if (!r.ok) throw new Error(r.status === 429 ? "the shared demo key is busy; add your own free key in js/config.js" : `the alerts service answered ${r.status}`);
      const j = await r.json();
      parkAlerts = {
        fetched: Date.now(),
        items: (j.data || []).map((a) => ({ title: a.title, description: a.description, category: a.category, url: a.url, date: a.lastIndexedDate })),
      };
      try { localStorage.setItem(alertsKey(), JSON.stringify(parkAlerts)); } catch { /* storage full */ }
      state.alertsError = null;
    } catch (ex) {
      state.alertsError = ex.name === "AbortError" ? "no response (weak signal?)" : ex.message;
    } finally { clearTimeout(timer); }
  }
  linkAlerts();
  renderAlerts();
  if (state.selected) selectTrail(state.selected, false);
  if (state.route) renderRoute();
}
// An alert is linked to a trail when its text names that trail.
function linkAlerts() {
  alertLinks.clear();
  for (const a of parkAlerts?.items || []) {
    const text = `${a.title} ${a.description}`.toLowerCase();
    for (const t of net.trails) {
      const full = t.name.toLowerCase(), base = full.replace(/ trail$/, "");
      if ((full.length >= 6 && text.includes(full)) || (base.length >= 8 && base !== full && text.includes(base))) {
        if (!alertLinks.has(t.name)) alertLinks.set(t.name, []);
        alertLinks.get(t.name).push(a);
      }
    }
  }
}
function alertsFor(names) {
  const out = new Set();
  for (const n of names) for (const a of alertLinks.get(n) || []) out.add(a);
  return [...out];
}
function alertsHtml(list) {
  return list.map((a) => `<div class="alert ${alertLevel(a) === "info" ? "info" : ""}">⚠ <b>Park alert:</b> ${esc(a.title)}${a.url ? ` <a href="${esc(a.url)}" target="_blank" rel="noopener">More</a>` : ""}</div>`).join("");
}
function renderAlerts() {
  const box = $("#park-alerts");
  if (!box) return;
  const hunting = meta().hunting_note ? `<div class="alert">🦌 ${esc(meta().hunting_note)}</div>` : "";
  if (!npsAlerts()) {
    box.innerHTML = `
      <h3 style="margin-top:4px">Alerts &amp; closures</h3>
      ${hunting}
      <p class="hint">${esc(net.park)} doesn't have a live alerts feed the app can read, so check the official page before you go:</p>
      ${meta().conditions_url ? `<p><a class="button" href="${esc(meta().conditions_url)}" target="_blank" rel="noopener">Official alerts &amp; closures</a></p>` : ""}
      ${meta().conditions_note ? `<p class="hint">${esc(meta().conditions_note)}</p>` : ""}`;
    return;
  }
  const when = parkAlerts ? new Date(parkAlerts.fetched).toLocaleString([], { month: "short", day: "numeric", hour: "numeric", minute: "2-digit" }) : null;
  const items = parkAlerts?.items || [];
  const order = { bad: 0, warn: 1, info: 2 };
  const sorted = items.slice().sort((a, b) => order[alertLevel(a)] - order[alertLevel(b)]);
  box.innerHTML = `
    <h3 style="margin-top:4px">Park alerts</h3>
    ${hunting}
    ${sorted.length ? sorted.map((a) => `
      <div class="park-alert ${alertLevel(a)}">
        <div><span class="pill ${alertLevel(a)}">${esc(a.category || "Alert")}</span> <b>${esc(a.title)}</b></div>
        <div class="hint">${esc((a.description || "").slice(0, 320))}${(a.description || "").length > 320 ? "…" : ""}</div>
        ${a.url ? `<div class="hint"><a href="${esc(a.url)}" target="_blank" rel="noopener">More from the park</a></div>` : ""}
      </div>`).join("") : parkAlerts ? `<p class="hint">No alerts posted for the park right now.</p>` : ""}
    <p class="hint">${when ? `Checked ${when}${navigator.onLine ? "" : " (saved; you're offline)"}.` : "Not checked yet."}
      ${state.alertsError ? ` Couldn't update: ${esc(state.alertsError)}.` : ""}
      Source: National Park Service. The park's own <a href="${esc(meta().conditions_url || PARK_CONDITIONS_URL)}" target="_blank" rel="noopener">alerts &amp; conditions page</a> can be more current. ${esc(meta().conditions_note ?? PARK_TEXT_ALERTS)}</p>
    <div class="row"><button id="alerts-refresh">Check again</button></div>`;
  $("#alerts-refresh").onclick = () => loadAlerts(true);
}


// ------------------------------------------------------------------ panel: collapsible sheet + tab order

const TAB_DEFAULT = ["route", "places", "trails", "progress", "weather"];
const TAB_LABEL = { route: "Route", places: "Places", trails: "Trails", progress: "My hikes", weather: "Conditions" };
const TAB_ORDER_KEY = "trailapp:tabOrder";

function tabOrder() {
  try {
    const o = JSON.parse(localStorage.getItem(TAB_ORDER_KEY) || "null");
    if (Array.isArray(o) && o.length === TAB_DEFAULT.length && TAB_DEFAULT.every((t) => o.includes(t))) return o;
  } catch { /* use default */ }
  return TAB_DEFAULT.slice();
}
function saveTabOrder(o) {
  try { localStorage.setItem(TAB_ORDER_KEY, JSON.stringify(o)); } catch { /* not saved */ }
  applyTabOrder();
  renderArrange();
}
function applyTabOrder() {
  const nav = $("#tabs"), arrange = $("#btn-arrange");
  for (const t of tabOrder()) nav.insertBefore(nav.querySelector(`[data-tab="${t}"]`), arrange);
}
function renderArrange() {
  const o = tabOrder();
  $("#arrange-list").innerHTML = o.map((t, i) => `
    <li><span class="name">${i + 1}. ${TAB_LABEL[t]}${i === 0 ? ' <span class="meta">(opens first)</span>' : ""}</span>
      <button data-move="${t}" data-dir="-1" ${i === 0 ? "disabled" : ""} aria-label="Move ${TAB_LABEL[t]} up">↑</button>
      <button data-move="${t}" data-dir="1" ${i === o.length - 1 ? "disabled" : ""} aria-label="Move ${TAB_LABEL[t]} down">↓</button></li>`).join("");
}

const isPhone = () => window.matchMedia("(max-width: 800px)").matches;
let sheet = "half";   // phone: collapsed | half | full;  computer: collapsed | half (shown)
function sheetHeights() {
  const head = $("#panel header").offsetHeight;
  return { collapsed: head, half: Math.round(window.innerHeight * 0.45), full: Math.round(window.innerHeight * 0.88) };
}
function setSheet(next) {
  sheet = next;
  const panel = $("#panel");
  panel.dataset.sheet = next;
  if (isPhone()) {
    $("#app").classList.remove("panel-hidden");
    const h = sheetHeights()[next];
    panel.style.height = `${h}px`;
    document.documentElement.style.setProperty("--sheet-h", `${h}px`);
    map?.setPadding({ top: 0, left: 0, right: 0, bottom: h });   // centre the map in the visible part
    $("#btn-collapse").innerHTML = next === "collapsed" ? "&#9652;" : "&#9662;";
    $("#btn-collapse").title = next === "collapsed" ? "Show the panel" : "Collapse the panel";
    $("#btn-panel").hidden = true;
  } else {
    panel.style.height = "";
    document.documentElement.style.setProperty("--sheet-h", "0px");
    $("#app").classList.toggle("panel-hidden", next === "collapsed");
    map?.setPadding({ top: 0, left: 0, right: 0, bottom: 0 });
    $("#btn-collapse").innerHTML = "&raquo;";
    $("#btn-collapse").title = "Hide the panel";
    $("#btn-panel").hidden = next !== "collapsed";
  }
}

// Drag the sheet by its top edge (phone), or tap the handle to collapse/expand.
function initSheet() {
  const panel = $("#panel"), header = $("#panel header");
  let startY = null, startH = 0, moved = false;
  header.addEventListener("pointerdown", (ev) => {
    if (!isPhone() || ev.target.closest("button")) return;
    startY = ev.clientY; startH = panel.offsetHeight; moved = false;
    panel.classList.add("dragging");
    header.setPointerCapture(ev.pointerId);
  });
  header.addEventListener("pointermove", (ev) => {
    if (startY === null) return;
    const dy = ev.clientY - startY;
    if (Math.abs(dy) > 6) moved = true;
    const hs = sheetHeights();
    panel.style.height = `${Math.min(hs.full, Math.max(hs.collapsed, startH - dy))}px`;
  });
  const end = () => {
    if (startY === null) return;
    startY = null;
    panel.classList.remove("dragging");
    if (!moved) { setSheet(sheet === "collapsed" ? "half" : "collapsed"); return; }   // a tap
    const h = panel.offsetHeight, hs = sheetHeights();
    const nearest = Object.entries(hs).sort((a, b) => Math.abs(a[1] - h) - Math.abs(b[1] - h))[0][0];
    setSheet(nearest);
  };
  header.addEventListener("pointerup", end);
  header.addEventListener("pointercancel", end);
  $("#btn-collapse").addEventListener("click", () => setSheet(sheet === "collapsed" ? "half" : "collapsed"));
  $("#btn-panel").addEventListener("click", () => setSheet("half"));
  window.addEventListener("resize", () => setSheet(sheet));
  // the map needs telling when its box changes size (computer panel shown/hidden)
  if ("ResizeObserver" in window) new ResizeObserver(() => map?.resize()).observe($("#map"));
  $("#arrange-list").addEventListener("click", (ev) => {
    const b = ev.target.closest("button[data-move]");
    if (!b) return;
    const o = tabOrder(), i = o.indexOf(b.dataset.move), j = i + Number(b.dataset.dir);
    if (j < 0 || j >= o.length) return;
    [o[i], o[j]] = [o[j], o[i]];
    saveTabOrder(o);
  });
  $("#arrange-reset").addEventListener("click", () => saveTabOrder(TAB_DEFAULT.slice()));
  $("#arrange-done").addEventListener("click", () => showTab(tabOrder()[0]));
}


// ------------------------------------------------------------------ parks

function applyPenalties() {
  setPenalties(g, { unofficial: !store.allowUnofficial, motorized: !store.allowMotorized });
}

function sharedUseHtml(edgeIds) {
  const es = edgeIds.map((id) => g.edgeById.get(id));
  const uses = [es.some((e) => e.h) && "horses", es.some((e) => e.b) && "bikes", es.some((e) => e.m) && "ATVs and dirt bikes"].filter(Boolean);
  return uses.length ? `<div class="hint">Shared with ${uses.join(", ").replace(/, ([^,]*)$/, " and $1")}.</div>` : "";
}

// Which park to open: the link (#francis-marion), else the last one used, else the only one.
function chooseParkId() {
  const ids = parksIndex.map((p) => p.id);
  const fromHash = location.hash.slice(1);
  if (ids.includes(fromHash)) return fromHash;
  let saved = null;
  try { saved = localStorage.getItem(PARK_KEY); } catch { /* none */ }
  if (ids.includes(saved)) return saved;
  return ids.length === 1 ? ids[0] : null;
}

function selectPark(id) {
  try { localStorage.setItem(PARK_KEY, id); } catch { /* not saved */ }
  if (location.hash.slice(1) !== id) history.replaceState(null, "", `#${id}`);
  location.reload();   // simplest way to swap every map layer, list and setting
}

async function showParkPicker(firstVisit) {
  const box = $("#park-picker");
  $("#pp-close").hidden = firstVisit;
  $("#pp-title").textContent = firstVisit ? "Choose a park" : "Switch park";
  const rows = await Promise.all(parksIndex.map(async (p) => {
    let offline = false;
    try { offline = await caches.has(`trail-tiles-park-${p.id}`); } catch { /* no caches */ }
    return `<li data-park="${esc(p.id)}" class="${p.id === parkId ? "current" : ""}">
      <span class="name"><b>${esc(p.name)}</b><br><span class="meta">${p.trails} trails · ${p.miles} mi${p.places ? ` · ${p.places} places` : ""}${offline ? " · ✓ offline map" : ""}${p.id === parkId ? " · open now" : ""}</span></span>
      <button data-copy="${esc(p.id)}" title="Copy a link straight to this park">Link</button></li>`;
  }));
  $("#pp-list").innerHTML = rows.join("") || `<li class="hint">No parks built yet. Run python3 pipeline/build_park.py &lt;park&gt; on your computer.</li>`;
  $("#pp-list").onclick = async (ev) => {
    const copy = ev.target.closest("button[data-copy]");
    if (copy) {
      const url = `${location.origin}${location.pathname}#${copy.dataset.copy}`;
      try { await navigator.clipboard.writeText(url); toast("Link copied. Send it to a friend to open this park directly."); }
      catch { toast(url, 8000); }
      return;
    }
    const li = ev.target.closest("li[data-park]");
    if (li && li.dataset.park !== parkId) selectPark(li.dataset.park);
    else if (li) box.hidden = true;
  };
  box.hidden = false;
}

// Offline maps used to live in one shared cache; each park now has its own. Clear the old one once.
async function migrateOfflineStorage() {
  if (!parkId || store.tilesLayout === 2 || !("caches" in window)) return;
  try {
    const had = (await caches.has("trail-tiles-park")) || store.offlineRoutes.length;
    await caches.delete("trail-tiles-park");
    for (const r of store.offlineRoutes) await caches.delete(routeCache(r.id));
    store.offlinePark = null;
    store.offlineRoutes = [];
    store.tilesLayout = 2;
    save();
    if (had) toast("The app now keeps offline maps per park. Please download this park's map again (Offline button).", 9000);
  } catch { /* try again next time */ }
}

// ------------------------------------------------------------------ wiring

function showTab(tab) {
  if (sheet === "collapsed") setSheet("half");   // whatever you opened should be visible
  if (tab === "arrange") renderArrange();
  state.tab = tab;
  $("#btn-offline").classList.toggle("on", tab === "offline");
  if (tab === "offline") renderOffline();
  document.querySelectorAll("#tabs button").forEach((b) => b.classList.toggle("active", b.dataset.tab === tab));
  document.querySelectorAll(".tab").forEach((s) => s.classList.toggle("active", s.id === `tab-${tab}`));
  updateRouteHint();
}

function chips(sel, attr, fn) {
  $(sel).addEventListener("click", (ev) => {
    const b = ev.target.closest("button");
    if (!b) return;
    $(sel).querySelectorAll("button").forEach((x) => x.classList.toggle("active", x === b));
    fn(b.dataset[attr]);
  });
}

function wire() {
  $("#tabs").addEventListener("click", (ev) => {
    const tab = ev.target.closest("button")?.dataset.tab;
    if (!tab) return;
    // tapping the tab that's already open collapses the panel on a phone (tap again to bring it back)
    if (isPhone() && tab === state.tab && sheet !== "collapsed") { setSheet("collapsed"); return; }
    showTab(tab);
  });
  initSheet();
  chips("#trail-filter", "f", (f) => { state.filter = f; renderTrailList(); });
  chips("#route-mode", "m", (m) => { state.routeMode = m; updateRouteHint(); });
  $("#place-cats").addEventListener("click", (ev) => {
    const b = ev.target.closest("button[data-cat]");
    if (!b) return;
    const on = new Set(visibleCats());
    on.has(b.dataset.cat) ? on.delete(b.dataset.cat) : on.add(b.dataset.cat);
    store.placeCats = Object.keys(CATS).filter((c) => on.has(c));
    save();
    map.setFilter("pois", placeFilter());
    renderPlaceCats();
    renderPlaceList();
  });
  $("#place-search").addEventListener("input", (ev) => { state.placeSearch = ev.target.value; renderPlaceList(); });
  $("#place-sort").addEventListener("change", (ev) => { state.placeSort = ev.target.value; renderPlaceList(); });
  $("#place-list").addEventListener("click", (ev) => { const li = ev.target.closest("li[data-place]"); if (li) selectPlace(li.dataset.place); });
  $("#place-detail").addEventListener("click", (ev) => {
    const act = ev.target.dataset.act;
    if (!act) return;
    if (act === "save-draft") return saveDraftPlace();
    if (act === "close") { state.selectedPlace = null; $("#place-detail").innerHTML = ""; return; }
    const p = placeById.get(state.selectedPlace);
    if (!p) return;
    if (act === "from-parking") routeFromParking(p);
    if (act === "add") { if (addPiece(pieceToPoint(g, state.pieces, [p.lon, p.lat]))) { showTab("route"); toast(`Added ${p.name} to your route.`); } }
    if (act === "weather") { showTab("weather"); loadWeather([p.lon, p.lat], p.name); }
    if (act === "delete") {
      store.places = store.places.filter((x) => x.id !== p.id);
      save(); refreshPlaces(); $("#place-detail").innerHTML = "";
    }
  });
  $("#btn-add-place").addEventListener("click", (ev) => {
    state.addingPlace = !state.addingPlace;
    ev.target.classList.toggle("on", state.addingPlace);
    $("#add-place-hint").hidden = !state.addingPlace;
  });
  $("#wpt-input").addEventListener("change", async (ev) => {
    let n = 0;
    for (const f of ev.target.files) {
      for (const w of parseGpxWaypoints(await f.text())) {
        store.places.push({ id: `m${Date.now()}${n}`, name: w.name, lon: w.lon, lat: w.lat, ele: null, note: `Imported from ${f.name}` });
        n++;
      }
    }
    ev.target.value = "";
    if (!n) return toast("No waypoints found in that file.");
    if (!visibleCats().includes("mine")) store.placeCats = [...visibleCats(), "mine"];
    save(); refreshPlaces(); toast(`Added ${n} place${n > 1 ? "s" : ""} to My places.`);
  });
  $("#trail-search").addEventListener("input", (ev) => { state.search = ev.target.value; renderTrailList(); });
  $("#trail-sort").addEventListener("change", (ev) => { state.sort = ev.target.value; renderTrailList(); });

  const pick = (ev) => { const li = ev.target.closest("li[data-name]"); if (li) { showTab("trails"); selectTrail(li.dataset.name); } };
  $("#trail-list").addEventListener("click", pick);
  $("#done-list").addEventListener("click", pick);

  $("#trail-detail").addEventListener("click", (ev) => {
    const act = ev.target.dataset.act, t = trailByName.get(state.selected);
    if (!act || !t) return;
    if (act === "done") setTrailDone(t, true);
    if (act === "undo") setTrailDone(t, false);
    if (act === "close") selectTrail(null);
    if (act === "weather") { showTab("weather"); loadWeather(trailCenter(t), t.name); }
  });

  $("#route-undo").addEventListener("click", () => {
    state.pieces.pop();
    rebuildRoute();
  });
  $("#route-clear").addEventListener("click", () => { state.pieces = []; rebuildRoute(); });
  $("#route-summary").addEventListener("click", (ev) => {
    const act = ev.target.dataset.act, r = state.route;
    if (!act || !r) return;
    if (act === "close") { addPiece(pieceToClose(g, state.pieces)); return; }
    if (act === "save-offline") { saveRouteOffline(); return; }
    if (act === "precheck") { renderPrecheck(); setTimeout(() => $("#precheck").scrollIntoView({ behavior: "smooth", block: "nearest" }), 50); return; }
    if (act === "gpx") download("route.gpx", toGpx("Planned route", r.coords, r.profile.map((p) => p[1])), "application/gpx+xml");
    if (act === "weather") { showTab("weather"); loadWeather(r.coords[Math.floor(r.coords.length / 2)], "your route"); }
    if (act === "hiked") {
      const res = markCovered(r.coords, planOf(r).name, 10, { plan: planOf(r) });
      showTab("progress");
      reportMarked(res, "Route marked as hiked");
    }
    if (act === "follow") {
      enableCompass();
      state.following = !state.following;
      if (state.following && !startWatch()) state.following = false;
      renderRoute();
      updateHud();
    }
  });

  $("#btn-record").addEventListener("click", toggleRecording);
  $("#gpx-input").addEventListener("change", async (ev) => {
    const files = [...ev.target.files];
    ev.target.value = "";
    for (const f of files) {
      const trk = parseGpxTrack(await f.text());
      const pts = trk.coords;
      if (pts.length < 2) { toast(`${f.name}: no track points found.`); continue; }
      reportMarked(markCovered(pts, f.name.replace(/\.gpx$/i, ""), 30,
        trk.times ? { times: trk.times, date: new Date(trk.times[0]).toISOString().slice(0, 10) } : {}),
        `Imported ${f.name}${trk.times ? "" : " (no timestamps, so it doesn't count toward your pace)"}`);
      setData("track", fc([line(pts)]));
      const bb = new maplibregl.LngLatBounds();
      pts.forEach((p) => bb.extend(p));
      map.fitBounds(bb, { padding: 60 });
    }
  });
  $("#btn-export").addEventListener("click", () => download(`trail-progress-${today()}.json`, JSON.stringify({ park: net.park, ...store }, null, 1), "application/json"));
  $("#progress-input").addEventListener("change", async (ev) => {
    try {
      const d = JSON.parse(await ev.target.files[0].text());
      const ids = new Set(store.places.map((x) => x.id));
      store = { ...store, done: { ...store.done, ...(d.done || {}) }, hikes: [...(d.hikes || []), ...store.hikes],
        places: [...store.places, ...(d.places || []).filter((x) => !ids.has(x.id))] };
      save(); refreshAll(); toast("Progress imported and merged.");
    } catch { toast("That file isn't a progress backup."); }
    ev.target.value = "";
  });
  let resetArmed = 0;
  $("#btn-reset").addEventListener("click", (ev) => {
    if (Date.now() - resetArmed > 4000) { resetArmed = Date.now(); ev.target.textContent = "Tap again to erase all progress"; return; }
    store = { ...store, done: {}, hikes: [] }; save(); refreshAll(); ev.target.textContent = "Reset"; resetArmed = 0;
  });

  $("#btn-locate").addEventListener("click", () => {
    enableCompass();   // must start from a tap on iPhone
    if (state.watchId === null) startWatch();
    else if (state.here) map.easeTo({ center: state.here, zoom: Math.max(map.getZoom(), 14) });
  });
  $("#btn-basemap").addEventListener("click", () => {
    if (state.topo && !state.streetOk) return toast("The street map needs signal. Reload the app once you're back online.");
    setTopo(!state.topo);
  });
  $("#btn-offline").addEventListener("click", () => showTab(state.tab === "offline" ? "trails" : "offline"));
  $("#show-saved").addEventListener("change", (ev) => { store.showSaved = ev.target.checked; save(); refreshSavedArea(); });
  $("#allow-unofficial").addEventListener("change", (ev) => {
    store.allowUnofficial = ev.target.checked;
    applyPenalties();
    save();
    toast(store.allowUnofficial ? "Routes may now use unofficial paths (shown dashed)." : "Routes will stick to official trails where possible.");
  });
  $("#avoid-motorized").addEventListener("change", (ev) => {
    store.allowMotorized = !ev.target.checked;
    applyPenalties();
    save();
    toast(store.allowMotorized ? "Routes may use trails shared with ATVs and dirt bikes." : "Routes will avoid ATV and dirt-bike trails where possible.");
  });
  $("#park-switch").addEventListener("click", () => showParkPicker(false));
  $("#pp-close").addEventListener("click", () => { $("#park-picker").hidden = true; });
  window.addEventListener("hashchange", () => {
    const id = location.hash.slice(1);
    if (id && id !== parkId && parksIndex.some((p) => p.id === id)) selectPark(id);
  });
  $("#offline-park").addEventListener("click", (ev) => {
    const act = ev.target.dataset.act;
    if (act === "dl-park") downloadPark();
    if (act === "cancel") state.dlAbort?.abort();
    if (act === "rm-park") removePark(ev.target);
  });
  $("#offline-routes").addEventListener("click", (ev) => {
    const b = ev.target.closest("button[data-act]");
    if (!b) return;
    const r = store.offlineRoutes.find((x) => x.id === b.dataset.id);
    if (!r) return;
    if (b.dataset.act === "open") openSavedRoute(r);
    if (b.dataset.act === "rm") removeSavedRoute(r);
  });
  const net_ = () => { $("#net-badge").hidden = navigator.onLine; if (!navigator.onLine && map && tileManifest) setTopo(true); };
  window.addEventListener("online", net_);
  window.addEventListener("offline", net_);
  net_();
  $("#weather-refresh").addEventListener("click", () => { const c = map.getCenter(); loadWeather([c.lng, c.lat], "map center"); });
}

async function main() {
  try {
    const r = await fetch("data/parks.json", { cache: "no-cache" });
    if (r.ok) parksIndex = await r.json();
  } catch { /* older single-park layout */ }
  parkId = chooseParkId();
  if (!parkId && parksIndex.length > 1) {
    // several parks and none chosen yet: ask first
    registerServiceWorker();
    $("#pp-close").addEventListener("click", () => { $("#park-picker").hidden = true; });
    showParkPicker(true);
    return;
  }
  if (parkId) { try { localStorage.setItem(PARK_KEY, parkId); } catch { /* fine */ } }
  try {
    const r = await fetch(dataUrl(parkId), { cache: "no-cache" });
    if (!r.ok) throw new Error(r.status);
    net = await r.json();
  } catch {
    $("#panel").innerHTML = `<div class="tab active"><h1>No trail data yet</h1>
      <p>On your computer, build a park and reload:</p><pre>python3 pipeline/build_park.py shenandoah</pre>
      ${navigator.onLine ? "" : "<p>You're offline, and this park hasn't been opened on this device with signal yet.</p>"}</div>`;
    return;
  }
  PARK_CACHE = parkId ? `trail-tiles-park-${parkId}` : "trail-tiles-park";
  g = buildGraph(net);
  for (const e of net.edges) keyOf.set(e.id, edgeKey(net, e));
  for (const t of net.trails) trailByName.set(t.name, t);
  storeKey = `trailapp:v1:${net.park}`;
  load();
  refitPace();
  applyPenalties();
  state.trackTimes = [];
  document.title = `${meta().short || net.park} trails`;
  $("#park-name").textContent = net.park;
  $("#park-switch").classList.toggle("has-more", parksIndex.length > 1);
  $("#motorized-option").hidden = !net.edges.some((e) => e.m);
  $("#attribution").textContent = `${net.attribution} Built ${net.generated.slice(0, 10)}.`;
  $("#weather-where").textContent = "Pick a trail and press “Weather here”, or use the map center.";
  applyTabOrder();
  setSheet("half");
  showTab(tabOrder()[0]);
  buildPlaces();
  buildPermits();
  try {
    const r = await fetch(`${tilesBase()}manifest.json`, { cache: "no-cache" });
    if (r.ok) tileManifest = await r.json();
  } catch { /* no offline tiles built yet */ }
  registerServiceWorker();
  wire();
  await initMap();
  setSheet(sheet);   // now that the map exists, give it the right padding
  renderPlaceCats();
  renderPlaceList();
  renderTrailList();
  renderProgress();
  updateRouteHint();
  $("#allow-unofficial").checked = !!store.allowUnofficial;
  $("#avoid-motorized").checked = !store.allowMotorized;
  migrateOfflineStorage();
  refreshSavedArea();
  offerUnfinished();
  loadAlerts();
  window.addEventListener("online", () => loadAlerts());
  window.addEventListener("pagehide", () => saveRecording(true));
  document.addEventListener("visibilitychange", () => { if (document.hidden) saveRecording(true); });
}

main();
