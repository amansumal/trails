// Service worker: lets the app open and run with no signal.
//
//  * App files and trail data: network first (so updates show up when online),
//    falling back to the saved copy when offline or the signal is too weak.
//  * Map tiles under /tiles/: from the phone's saved downloads first
//    (park download or saved routes), otherwise from the network.
//  * Anything on other sites (street map, weather) goes straight to the network.

const SHELL = "trail-shell-v9";
const SHELL_FILES = [
  "./", "index.html", "css/app.css", "js/app.js", "js/graph.js", "js/config.js", "js/permits.js",
  "vendor/maplibre-gl.js", "vendor/maplibre-gl.css",
  "manifest.webmanifest", "icons/icon-192.png", "icons/icon-512.png", "icons/apple-touch-icon.png",
  "data/parks.json",   // each park's data and map manifest are saved the first time that park is opened
];
const NETWORK_TIMEOUT_MS = 4000;

self.addEventListener("install", (event) => {
  event.waitUntil((async () => {
    const cache = await caches.open(SHELL);
    // one at a time so a missing optional file (e.g. no offline tiles yet) doesn't block install
    await Promise.allSettled(SHELL_FILES.map((f) => cache.add(new Request(f, { cache: "reload" }))));
    await self.skipWaiting();
  })());
});

self.addEventListener("activate", (event) => {
  event.waitUntil((async () => {
    for (const key of await caches.keys()) {
      if (key.startsWith("trail-shell-") && key !== SHELL) await caches.delete(key);
    }
    await self.clients.claim();
  })());
});

function withTimeout(promise, ms) {
  return new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error("timeout")), ms);
    promise.then((v) => { clearTimeout(t); resolve(v); }, (e) => { clearTimeout(t); reject(e); });
  });
}

async function networkFirst(request) {
  const cache = await caches.open(SHELL);
  try {
    const res = await withTimeout(fetch(request), NETWORK_TIMEOUT_MS);
    if (res.ok) cache.put(request, res.clone());
    return res;
  } catch (err) {
    const hit = await cache.match(request, { ignoreSearch: true });
    if (hit) return hit;
    if (request.mode === "navigate") {
      const page = await cache.match("index.html");
      if (page) return page;
    }
    throw err;
  }
}

async function tileFirst(request) {
  const hit = await caches.match(request, { ignoreSearch: true });
  if (hit) return hit;
  try {
    return await fetch(request);
  } catch {
    // offline and not downloaded: a clean 404 so the map just leaves it blank
    return new Response("", { status: 404, statusText: "Not downloaded" });
  }
}

self.addEventListener("fetch", (event) => {
  const req = event.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;           // other sites: browser default
  const scope = new URL(self.registration.scope).pathname;
  const path = url.pathname.startsWith(scope) ? url.pathname.slice(scope.length) : url.pathname;
  if (path.startsWith("tiles/") && !path.endsWith("manifest.json")) {
    event.respondWith(tileFirst(req));
  } else {
    event.respondWith(networkFirst(req));
  }
});
