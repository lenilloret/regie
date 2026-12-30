// Réseau d'abord, copie gardée sinon : toujours à jour en ligne, et la Régie s'ouvre aussi sans réseau.
const C = 'regie', F = ['./', 'index.html', 'mesh.js', 'relance.html', 'app.webmanifest', 'icone-192.png', 'icone-512.png'];
addEventListener('install', e => { skipWaiting(); e.waitUntil(caches.open(C).then(c => c.addAll(F.map(u => new Request(u, { cache: 'reload' }))))); });
addEventListener('activate', e => e.waitUntil(clients.claim()));
addEventListener('fetch', e => {
  const u = new URL(e.request.url); if (e.request.method !== 'GET' || u.origin !== location.origin || !u.href.startsWith(registration.scope)) return;
  e.respondWith((async () => {
    const c = await caches.open(C), old = await c.match(e.request, { ignoreSearch: true });
    const net = fetch(e.request.url, { cache: 'no-cache' }).then(r => { if (r.ok) c.put(e.request, r.clone()); return r; });
    if (!old) return net;
    net.catch(() => {}); // le réseau peut traîner : au bout de 4 s, on ouvre la copie
    return Promise.race([net.then(r => r.ok ? r : old, () => old), new Promise(r => setTimeout(() => r(old), 4000))]);
  })());
});
