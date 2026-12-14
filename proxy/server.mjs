#!/usr/bin/env node
import { classicBrowser, normalizeUserUrl, readPostBody, sendLegacyRequired, sendVerifiedHtml } from './access.mjs';
import { LEAN_BIN, buildChromeBar, compilePortal, compileWithLean } from './portal.mjs';
import { INGRESS, PROXY, startIsolatedProxy } from './network.mjs';
import { createHash, randomBytes } from 'node:crypto';
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { chromium, CHROME_PATH, VIEWPORT, dismissCookieBanners, extractPageDom } from '../extractor/extract.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT_DIR = path.resolve(__dirname, '..');
const ASSETS_DIR = process.env.OS9X_ASSET_DIR || path.join(ROOT_DIR, 'out', 'assets');
const IMG_CACHE_DIR = path.join(path.dirname(ASSETS_DIR), 'img_cache');
const PORT = Number(process.env.PORT || 2000);
const HOST = process.env.HOST || '127.0.0.1';
const MICROVM = process.env.OS9X_MICROVM === '1';
const LEGACY_ONLY = process.env.LEGACY_ONLY === '1';

fs.mkdirSync(ASSETS_DIR, { recursive: true });
fs.mkdirSync(IMG_CACHE_DIR, { recursive: true });

// Rewrite external https:// / http:// / // image URLs through plain-HTTP /img?u=... so
// classic HTML 4.01 browsers without TLS 1.2/1.3, SNI, or WebP/AVIF support can load every image natively.
function rewriteExternalImagesForRetroProxy(nodes) {
  if (!Array.isArray(nodes)) return;
  for (const node of nodes) {
    if (!node || node.kind !== 'element') continue;
    if (typeof node.src === 'string') {
      const abs = node.src.startsWith('//') ? `https:${node.src}` : node.src;
      if (/^https?:\/\//i.test(abs)) {
        node.src = `/img?u=${encodeURIComponent(abs)}`;
      }
    }
    if (node.style && typeof node.style.bgImage === 'string') {
      const absBg = node.style.bgImage.startsWith('//') ? `https:${node.style.bgImage}` : node.style.bgImage;
      if (/^https?:\/\//i.test(absBg)) {
        node.style.bgImage = `/img?u=${encodeURIComponent(absBg)}`;
      }
    }
    if (Array.isArray(node.children)) {
      rewriteExternalImagesForRetroProxy(node.children);
    }
  }
}

// Detect classic formats that 1998-2001 browsers (Win98 IE5, Mac OS 9 IE5/Classilla) decode natively.
function detectClassicImageMime(buf) {
  if (!buf || buf.length < 4) return null;
  if (buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff) return 'image/jpeg';
  if (buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4e && buf[3] === 0x47) return 'image/png';
  if (buf[0] === 0x47 && buf[1] === 0x49 && buf[2] === 0x46 && buf[3] === 0x38) return 'image/gif';
  if (buf[0] === 0x42 && buf[1] === 0x4d) return 'image/bmp';
  if (buf[0] === 0x00 && buf[1] === 0x00 && buf[2] === 0x01 && buf[3] === 0x00) return 'image/x-icon';
  return null;
}

let imgTranscodePagePromise = null;
async function getImgTranscodePage() {
  if (!imgTranscodePagePromise) {
    imgTranscodePagePromise = (async () => {
      const ctx = await browser.newContext({ viewport: { width: 64, height: 64 } });
      return ctx.newPage();
    })();
  }
  return imgTranscodePagePromise;
}

// Transcode modern image formats (WebP, AVIF, SVG, etc.) to baseline JPEG or PNG for classic browsers.
async function transcodeToClassicImage(buf, rawMime) {
  const mime = rawMime && rawMime.startsWith('image/') ? rawMime : 'image/webp';
  const dataUrl = `data:${mime};base64,${buf.toString('base64')}`;
  const page = await getImgTranscodePage();
  const out = await page.evaluate(async ({ src, isSvg }) => {
    const img = new Image();
    await new Promise((resolve, reject) => {
      img.onload = resolve;
      img.onerror = () => reject(new Error('decode failed'));
      img.src = src;
    });
    const nw = img.naturalWidth || img.width || 1;
    const nh = img.naturalHeight || img.height || 1;
    const scale = Math.min(1, 1024 / Math.max(nw, nh));
    const w = Math.max(1, Math.round(nw * scale));
    const h = Math.max(1, Math.round(nh * scale));
    const canvas = document.createElement('canvas');
    canvas.width = w;
    canvas.height = h;
    const ctx = canvas.getContext('2d');
    const usePng = isSvg || (w <= 128 && h <= 128);
    if (!usePng) {
      ctx.fillStyle = '#ffffff';
      ctx.fillRect(0, 0, w, h);
    }
    ctx.drawImage(img, 0, 0, w, h);
    const outMime = usePng ? 'image/png' : 'image/jpeg';
    const encoded = usePng ? canvas.toDataURL('image/png') : canvas.toDataURL('image/jpeg', 0.85);
    const idx = encoded.indexOf(',');
    return { mime: outMime, b64: idx >= 0 ? encoded.slice(idx + 1) : '' };
  }, { src: dataUrl, isSvg: mime.includes('svg') });
  if (!out || !out.b64) return null;
  return { buf: Buffer.from(out.b64, 'base64'), ct: out.mime };
}

// --- Persistent Headless Chrome Session Manager ---

let browser;
let warmPage;
let shuttingDown = false;
let queue = Promise.resolve();
let queued = 0;
const sessions = new Map();
const SESSION_LIMIT = 4;
const SESSION_IDLE_MS = 15 * 60 * 1000;
const MAX_IMAGE_BYTES = 10 * 1024 * 1024;
const RENDER_ROUTES = new Set(['/go', '/click', '/form', '/back', '/reload']);
const CLIENT_RENDER_BURST = 10;
const CLIENT_RENDER_PER_MINUTE = 30;
const TOTAL_RENDER_BURST = 24;
const TOTAL_RENDER_PER_MINUTE = 120;
const RENDER_LIMIT_IDLE_MS = 10 * 60 * 1000;
const clientRenderBuckets = new Map();
const totalRenderBucket = { tokens: TOTAL_RENDER_BURST, updatedAt: performance.now() };

function refillRenderBucket(bucket, burst, perMinute, now) {
  bucket.tokens = Math.min(burst, bucket.tokens + (now - bucket.updatedAt) * perMinute / 60_000);
  bucket.updatedAt = now;
  return Math.max(0, Math.ceil((1 - bucket.tokens) * 60 / perMinute));
}

function renderRetryAfter(clientAddress) {
  const now = performance.now();
  const totalRetry = refillRenderBucket(totalRenderBucket, TOTAL_RENDER_BURST, TOTAL_RENDER_PER_MINUTE, now);
  if (totalRetry) return totalRetry;

  const client = clientRenderBuckets.get(clientAddress) || { tokens: CLIENT_RENDER_BURST, updatedAt: now };
  const clientRetry = refillRenderBucket(client, CLIENT_RENDER_BURST, CLIENT_RENDER_PER_MINUTE, now);
  if (clientRetry) return clientRetry;

  client.tokens -= 1;
  totalRenderBucket.tokens -= 1;
  clientRenderBuckets.set(clientAddress, client);
  return 0;
}

function serialized(fn) {
  if (queued >= 8) {
    throw Object.assign(new Error('Renderer busy. Try again shortly.'), { status: 503 });
  }
  queued += 1;
  const next = queue.then(fn).finally(() => { queued -= 1; });
  queue = next.catch(() => {});
  return next;
}

async function newPage() {
  const context = await browser.newContext({
    viewport: VIEWPORT,
    deviceScaleFactor: 1,
    acceptDownloads: false,
    serviceWorkers: LEGACY_ONLY ? 'block' : 'allow',
  });
  return context.newPage();
}

function sessionId(req) {
  if (!LEGACY_ONLY) return 'local';
  return (req.headers.cookie || '').match(/(?:^|;\s*)os9x=([0-9a-f]{32})(?:;|$)/)?.[1];
}

async function ensurePage(req, res) {
  const previousId = sessionId(req);
  let session = sessions.get(previousId);
  if (MICROVM && !session && req.url.split('?')[0] !== '/go') {
    throw Object.assign(new Error('Session expired. Please return to the home page.'), { status: 410 });
  }
  if (!session) {
    if (sessions.size >= SESSION_LIMIT) {
      const [oldId, old] = sessions.entries().next().value;
      sessions.delete(oldId);
      await old.page.context().close();
      fs.rmSync(path.join(ASSETS_DIR, oldId), { recursive: true, force: true });
    }
    const id = LEGACY_ONLY ? randomBytes(16).toString('hex') : 'local';
    const page = warmPage || await newPage();
    warmPage = undefined;
    session = { id, page };
    if (LEGACY_ONLY) {
      res.setHeader('Set-Cookie', `os9x=${id}; Path=/; HttpOnly; SameSite=Lax`);
    }
  }
  sessions.delete(session.id);
  session.usedAt = Date.now();
  sessions.set(session.id, session);
  return session;
}

async function settlePage(p, waitMs = 180) {
  await p.waitForLoadState('domcontentloaded', { timeout: 12000 }).catch(() => {});
  if (waitMs > 0) {
    await p.waitForTimeout(waitMs);
  }
}

async function extractAndCompileCurrentPage({ page: p, id }, statusNote = '') {
  const t0 = Date.now();
  const computedDom = await extractPageDom(p, {
    assetsDir: LEGACY_ONLY ? path.join(ASSETS_DIR, id) : ASSETS_DIR,
    assetUrlPrefix: '/assets/',
    proxyMode: true,
    viewportWidth: VIEWPORT.width,
    captureTabs: true,
  });
  const currentUrl = p.url();
  const msExtract = Date.now() - t0;
  rewriteExternalImagesForRetroProxy(computedDom.body);
  const note = statusNote ? `${statusNote} (${msExtract}ms)` : `${msExtract}ms`;
  computedDom.body = [buildChromeBar(currentUrl, note), ...computedDom.body];
  const t1 = Date.now();
  const { html, stats } = await compileWithLean(computedDom);
  const msLean = Date.now() - t1;
  return { html, stats, currentUrl, msExtract, msLean };
}

// --- HTTP Server ---

const server = http.createServer(async (req, res) => {
  try {
    if (req.socket.destroyed) return;
    const reqUrl = new URL(req.url || '/', `http://${HOST}:${PORT}`);
    if (LEGACY_ONLY && !classicBrowser(req)) {
      sendLegacyRequired(req, res);
      return;
    }
    const pathname = reqUrl.pathname;
    if (MICROVM && pathname !== '/go' && (RENDER_ROUTES.has(pathname) ||
        pathname === '/img' || pathname.startsWith('/assets/'))) {
      const session = sessions.get(sessionId(req));
      if (!session || Date.now() - session.usedAt >= SESSION_IDLE_MS) {
        res.writeHead(410, { 'Content-Type': 'text/plain', 'Cache-Control': 'no-store' });
        return res.end('Session expired. Please return to the home page.');
      }
    }

    if (LEGACY_ONLY && RENDER_ROUTES.has(pathname)) {
      const retryAfter = renderRetryAfter(MICROVM ? req.headers['x-os9x-client'] : req.socket.remoteAddress);
      if (retryAfter) {
        const message = 'Too many render requests. Try again shortly.\n';
        res.writeHead(429, {
          'Content-Type': 'text/plain; charset=us-ascii',
          'Content-Length': message.length,
          'Cache-Control': 'no-store',
          'Retry-After': String(retryAfter),
        });
        res.end(message);
        return;
      }
    }

    // 1b. Plain-HTTP image proxy for classic HTML 4.01 browsers (no TLS 1.2/1.3 or SNI)
    if (pathname === '/img') {
      const target = reqUrl.searchParams.get('u') || '';
      if (!/^https?:\/\//i.test(target)) {
        res.writeHead(400, { 'Content-Type': 'text/plain; charset=us-ascii' });
        res.end('Invalid image URL');
        return;
      }
      const key = createHash('sha256').update(target).digest('hex').slice(0, 20);
      const dataPath = path.join(IMG_CACHE_DIR, `${key}.bin`);
      const metaPath = path.join(IMG_CACHE_DIR, `${key}.ct`);
      if (fs.existsSync(dataPath) && fs.existsSync(metaPath)) {
        const ct = fs.readFileSync(metaPath, 'utf8').trim() || 'application/octet-stream';
        const buf = fs.readFileSync(dataPath);
        res.writeHead(200, {
          'Content-Type': ct,
          'Content-Length': String(buf.length),
          'Cache-Control': 'public, max-age=86400',
        });
        res.end(buf);
        return;
      }
      try {
        const upstream = await fetch(target, {
          signal: AbortSignal.timeout(8000),
          headers: {
            'User-Agent':
              'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36',
            Accept: 'image/jpeg,image/png,image/gif,*/*;q=0.5',
          },
        });
        if (!upstream.ok) {
          await upstream.body?.cancel();
          res.writeHead(upstream.status, { 'Content-Type': 'text/plain; charset=us-ascii' });
          res.end('Upstream image error');
          return;
        }
        const rawCt = (upstream.headers.get('content-type') || 'image/jpeg').split(';')[0].trim().toLowerCase();
        const chunks = [];
        let size = 0;
        for await (const chunk of upstream.body) {
          size += chunk.byteLength;
          if (size > MAX_IMAGE_BYTES) throw new Error('Image too large');
          chunks.push(chunk);
        }
        let buf = Buffer.concat(chunks);
        let ct = detectClassicImageMime(buf);
        if (!ct) {
          // Only send decoded pixels. Never return arbitrary upstream HTML on our origin.
          const transcoded = await transcodeToClassicImage(buf, rawCt);
          if (!transcoded?.buf.length) throw new Error('Invalid image');
          ({ buf, ct } = transcoded);
        }
        if (buf.length > 0 && buf.length <= MAX_IMAGE_BYTES) {
          fs.writeFileSync(dataPath, buf);
          fs.writeFileSync(metaPath, ct, 'utf8');
        }
        res.writeHead(200, {
          'Content-Type': ct,
          'Content-Length': String(buf.length),
          'Cache-Control': 'public, max-age=86400',
        });
        res.end(buf);
      } catch {
        res.writeHead(502, { 'Content-Type': 'text/plain; charset=us-ascii' });
        res.end('Image fetch failed');
      }
      return;
    }

    // 1. Static rasterized PNG assets
    if (pathname.startsWith('/assets/')) {
      const fname = path.basename(pathname);
      const id = sessionId(req);
      const fpath = id && path.join(ASSETS_DIR, ...(LEGACY_ONLY ? [id, fname] : [fname]));
      if (fpath && fname.endsWith('.png') && fs.existsSync(fpath)) {
        res.writeHead(200, {
          'Content-Type': 'image/png',
          'Content-Length': fs.statSync(fpath).size,
          'Cache-Control': LEGACY_ONLY ? 'private, max-age=86400' : 'public, max-age=86400',
        });
        const stream = fs.createReadStream(fpath);
        stream.on('error', () => res.destroy());
        stream.pipe(res);
      } else {
        res.writeHead(404, { 'Content-Type': 'text/plain' });
        res.end('Asset not found');
      }
      return;
    }

    // 2. Portal Home (compiled via Lean 4!)
    if (pathname === '/' || pathname === '/home') {
      const { html, stats } = portal;
      sendVerifiedHtml(res, html, stats);
      return;
    }

    // 3. Navigate to URL: GET /go?u=...
    if (pathname === '/go') {
      const rawU = reqUrl.searchParams.get('u') || '';
      const target = normalizeUserUrl(rawU, LEGACY_ONLY);
      if (!target) {
        const { html, stats } = portal;
        sendVerifiedHtml(res, html, stats);
        return;
      }
      const tReq = Date.now();
      const result = await serialized(async () => {
        const session = await ensurePage(req, res);
        const { page: p } = session;
        const tNav0 = Date.now();
        await p.goto(target, { waitUntil: 'domcontentloaded', timeout: 20000 });
        await settlePage(p, 180);
        await dismissCookieBanners(p);
        const msNav = Date.now() - tNav0;
        const r = await extractAndCompileCurrentPage(session, 'Loaded');
        return { ...r, msNav, msTotal: Date.now() - tReq };
      });
      console.log(
        `[proxy] GET /go (total=${result.msTotal}ms: nav=${result.msNav}ms, extract=${result.msExtract}ms, lean=${result.msLean}ms, bytes=${result.html.length})`
      );
      sendVerifiedHtml(res, result.html, result.stats);
      return;
    }

    // 4. Live Click Proxy: GET /click?cid=cN
    if (pathname === '/click') {
      const cid = reqUrl.searchParams.get('cid') || '';
      const result = await serialized(async () => {
        const session = await ensurePage(req, res);
        const { page: p } = session;
        const sel = `[data-w2k-cid="${cid.replace(/"/g, '')}"]`;
        const loc = p.locator(sel).first();
        if ((await loc.count()) > 0) {
          await loc.click({ timeout: 4000 }).catch(() => {});
          await settlePage(p, 250);
        }
        return extractAndCompileCurrentPage(session, `Clicked ${cid}`);
      });
      console.log(`[proxy] CLICK (lean=${result.msLean}ms)`);
      sendVerifiedHtml(res, result.html, result.stats);
      return;
    }

    // 5. Live Form Submission Proxy: POST/GET /form?fid=fN
    if (pathname === '/form') {
      const fid = reqUrl.searchParams.get('fid') || '';
      let params;
      if (req.method === 'POST') {
        const bodyStr = await readPostBody(req);
        params = new URLSearchParams(bodyStr);
      } else {
        params = new URLSearchParams(reqUrl.searchParams);
        params.delete('fid');
      }

      const result = await serialized(async () => {
        const session = await ensurePage(req, res);
        const { page: p } = session;
        const formSel = `form[data-w2k-fid="${fid.replace(/"/g, '')}"]`;
        const formLoc = p.locator(formSel).first();

        if ((await formLoc.count()) > 0) {
          let lastTextInput = null;
          for (const [k, v] of params.entries()) {
            const safeK = k.replace(/["\\]/g, '\\$&');
            const fieldLoc = formLoc
              .locator(`[name="${safeK}"], [data-w2k-fname="${safeK}"]`)
              .first();
            if ((await fieldLoc.count()) === 0) continue;

            const info = await fieldLoc.evaluate((el) => ({
              tag: el.tagName.toLowerCase(),
              type: (el.getAttribute('type') || 'text').toLowerCase(),
              visible: el.offsetWidth > 0 && el.offsetHeight > 0,
            }));

            if (info.type === 'hidden' || info.type === 'submit' || info.type === 'button' || info.type === 'reset') {
              continue;
            }
            if (info.tag === 'select') {
              await fieldLoc.selectOption(v).catch(() => {});
            } else if (info.type === 'checkbox' || info.type === 'radio') {
              await fieldLoc.check().catch(() => {});
            } else if (info.visible) {
              await fieldLoc.click({ timeout: 2500 }).catch(() => {});
              await fieldLoc.fill(v, { timeout: 2500 }).catch(() => {});
              lastTextInput = fieldLoc;
            }
          }

          // Playwright waits for navigations initiated by press/click. A second
          // unconditional navigation wait stalls forms handled in JavaScript.
          const submitBtn = formLoc
            .locator('button[type="submit"], input[type="submit"], button:not([type])')
            .first();
          if (lastTextInput) {
            await lastTextInput.press('Enter', { timeout: 8000 }).catch(() => {});
          } else if ((await submitBtn.count()) > 0) {
            await submitBtn.click({ timeout: 8000 }).catch(() => {});
          } else {
            await formLoc.evaluate((f) => {
              if (typeof f.requestSubmit === 'function') f.requestSubmit();
              else f.submit();
            }).catch(() => {});
          }
          await settlePage(p, 450);
        }
        return extractAndCompileCurrentPage(session, `Submitted ${fid}`);
      });
      console.log(`[proxy] FORM (lean=${result.msLean}ms, bytes=${result.html.length})`);
      sendVerifiedHtml(res, result.html, result.stats);
      return;
    }

    // 6. Browser History Back / Reload
    if (pathname === '/back') {
      const result = await serialized(async () => {
        const session = await ensurePage(req, res);
        const { page: p } = session;
        await p.goBack({ waitUntil: 'domcontentloaded', timeout: 10000 }).catch(() => {});
        await settlePage(p, 180);
        return extractAndCompileCurrentPage(session, 'Back');
      });
      sendVerifiedHtml(res, result.html, result.stats);
      return;
    }

    if (pathname === '/reload') {
      const result = await serialized(async () => {
        const session = await ensurePage(req, res);
        const { page: p } = session;
        await p.reload({ waitUntil: 'domcontentloaded', timeout: 15000 }).catch(() => {});
        await settlePage(p, 180);
        return extractAndCompileCurrentPage(session, 'Reloaded');
      });
      sendVerifiedHtml(res, result.html, result.stats);
      return;
    }

    res.writeHead(404, { 'Content-Type': 'text/plain' });
    res.end('Not found');
  } catch (err) {
    console.error('[proxy] Error:', MICROVM ? err.name : err);
    res.writeHead(err.status || 500, { 'Content-Type': 'text/plain; charset=us-ascii' });
    res.end(err.status ? err.message : 'The page could not be rendered.');
  }
});

async function shutdown() {
  shuttingDown = true;
  if (browser) {
    await browser.close().catch(() => {});
  }
  server.close(() => process.exit(0));
}

process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);

if (MICROVM) startIsolatedProxy();
const portal = await compilePortal(VIEWPORT.width);
browser = await chromium.launch({
  executablePath: CHROME_PATH,
  headless: true,
  chromiumSandbox: LEGACY_ONLY,
  proxy: MICROVM ? { server: PROXY } : undefined,
  args: ['--disable-dev-shm-usage', '--disable-quic'],
});
browser.on('disconnected', () => {
  if (!shuttingDown) process.exit(1);
});
warmPage = await newPage();
if (LEGACY_ONLY) {
  setInterval(() => {
    const now = performance.now();
    for (const [address, bucket] of clientRenderBuckets) {
      if (now - bucket.updatedAt >= RENDER_LIMIT_IDLE_MS) clientRenderBuckets.delete(address);
    }
    if (queued) return;
    serialized(async () => {
      for (const [id, session] of sessions) {
        if (Date.now() - session.usedAt < SESSION_IDLE_MS) continue;
        sessions.delete(id);
        await session.page.context().close();
        fs.rmSync(path.join(ASSETS_DIR, id), { recursive: true, force: true });
      }
    }).catch(console.error);
  }, 60_000).unref();
}
const listen = MICROVM ? { path: INGRESS, writableAll: true } : { port: PORT, host: HOST };
server.listen(listen, () => {
  console.log('[html2000-proxy] Listening on', MICROVM ? INGRESS : `http://${HOST}:${PORT}/`);
  console.log(`[html2000-proxy] Lean 4 verified compiler: ${LEAN_BIN}`);
  console.log('[html2000-proxy] Chromium warmed');
});
