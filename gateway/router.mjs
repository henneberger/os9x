import https from 'node:https';
import { isIP } from 'node:net';
import { pipeline } from 'node:stream/promises';
import { classicBrowser, normalizeUserUrl, readPostBody, sendLegacyRequired, sendVerifiedHtml } from '../proxy/access.mjs';

const ASSET = /^\/assets\/(?:img|css|bg|svg)_[0-9a-f]{12}\.png$/;
const SESSION = /(?:^|;\s*)os9x=([0-9a-f]{32})(?:;|$)/;
const EXPIRED = 'This browser session expired. Please return to the home page and open the site again.\n';

function error(res, status, message, headers = {}) {
  res.writeHead(status, { 'Content-Type': 'text/plain; charset=us-ascii', 'Cache-Control': 'no-store', ...headers });
  res.end(message);
}

// Only a non-empty /go request can allocate a new browser. The other paths
// require a session issued by a renderer, including images and rasterized PNGs.
export function route(method, url) {
  const path = url.pathname;
  const query = url.searchParams;
  const home = path === '/' || path === '/home' || (path === '/go' && !(query.get('u') || '').trim());
  if (method !== 'GET' && !(home && method === 'HEAD') && !(path === '/form' && method === 'POST')) {
    return { status: 405, allow: home ? 'GET, HEAD' : path === '/form' ? 'GET, POST' : 'GET' };
  }
  if (home) return { home: true };
  if (path === '/go' || path === '/img') {
    const raw = query.get('u') || '';
    if (path === '/img' && !/^https?:\/\//i.test(raw)) return { status: 400 };
    normalizeUserUrl(raw);
  } else if (path === '/form' || path === '/click') {
    const ok = path === '/form' ? /^f\d+$/.test(query.get('fid')) : /^c\d+$/.test(query.get('cid'));
    if (!ok) return { status: 400 };
  } else if (path !== '/back' && path !== '/reload' && !ASSET.test(path)) {
    return { status: 404 };
  }
  return { start: path === '/go', media: path === '/img' || ASSET.test(path) };
}

// Use the HTTP client directly. fetch adds Sec-Fetch-Mode, which identifies
// a modern browser, and may transform the binary output or follow redirects.
export function forward({ endpoint, token, method, path, userAgent, address, cookie, body }) {
  const headers = {
    'X-aws-proxy-auth': token,
    'User-Agent': userAgent,
    'X-OS9X-Client': address,
  };
  if (cookie) headers.Cookie = 'os9x=' + cookie;
  if (body !== undefined) {
    headers['Content-Type'] = 'application/x-www-form-urlencoded';
    headers['Content-Length'] = Buffer.byteLength(body);
  }
  return new Promise((resolve, reject) => {
    const upstream = https.request({
      hostname: endpoint, path, method, headers, signal: AbortSignal.timeout(45_000),
    }, resolve);
    upstream.on('error', reject);
    upstream.end(body);
  });
}

export function createGateway({ portal, fleet, request = forward, log = console.log }) {
  return async (req, res) => {
    const started = Date.now();
    let kind = 'rejected';
    res.once('finish', () => log({ kind, status: res.statusCode, ms: Date.now() - started }));
    try {
      if (!classicBrowser(req)) return sendLegacyRequired(req, res);
      if (!/^\/(?!\/)/.test(req.url)) return error(res, 400, 'Invalid request');
      const url = new URL(req.url, 'http://os9x.com');
      const action = route(req.method, url);
      if (action.status === 405) return error(res, 405, 'Method not allowed', { Allow: action.allow });
      if (action.status) return error(res, action.status, action.status === 404 ? 'Not found' : 'Invalid request');
      if (action.home) {
        kind = 'portal';
        const cache = url.pathname === '/' ? { 'Cache-Control': 'public, max-age=0, s-maxage=300' } : {};
        return sendVerifiedHtml(res, portal.html, portal.stats, cache);
      }
      kind = action.media ? 'media' : url.pathname.slice(1);
      const cookie = req.headers.cookie?.match(SESSION)?.[1];
      if (!cookie && !action.start) return error(res, 410, EXPIRED);
      const address = req.headers['x-os9x-client'];
      if (!isIP(address)) return error(res, 403, 'Missing viewer address');
      const body = req.method === 'POST' ? await readPostBody(req) : undefined;
      const worker = await fleet.connect(cookie, action.start);
      if (!worker) return error(res, 410, EXPIRED);
      const upstream = await request({
        ...worker, address, method: req.method, path: url.pathname + url.search,
        cookie: worker.resume ? cookie : undefined, userAgent: req.headers['user-agent'], body,
      });
      // The upstream may close while the session mapping is being written.
      // Keep the response error handled until pipeline takes over.
      upstream.on('error', () => {});
      const headers = { 'cache-control': 'private, no-store', 'x-content-type-options': 'nosniff' };
      for (const key of ['content-type', 'content-length', 'retry-after', 'x-html2000-verified', 'x-html2000-stats']) {
        if (upstream.headers[key]) headers[key] = upstream.headers[key];
      }
      const issued = upstream.headers['set-cookie']?.[0]?.match(SESSION)?.[1];
      if (issued) headers['set-cookie'] = 'os9x=' + issued + '; Path=/; HttpOnly; SameSite=Lax';
      if (upstream.statusCode === 200) {
        if (action.media) {
          headers['cache-control'] = 'private, max-age=86400';
        } else if (issued || worker.resume) {
          try {
            await fleet.remember(issued || cookie, worker);
          } catch (err) {
            upstream.destroy();
            throw err;
          }
        }
      }
      if (upstream.errored) throw upstream.errored;
      res.writeHead(upstream.statusCode, headers);
      await pipeline(upstream, res);
    } catch (err) {
      if (res.headersSent) return res.destroy();
      if (err.status === 400 || err.status === 413) return error(res, err.status, err.message);
      log({ kind, failure: err.name, code: err.code, requestId: err.$metadata?.requestId });
      error(res, 503, 'The browser is busy. Please try again shortly.\n', { 'Retry-After': '5' });
    }
  };
}
