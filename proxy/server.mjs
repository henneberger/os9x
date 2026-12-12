#!/usr/bin/env node
import { spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { chromium, CHROME_PATH, VIEWPORT, dismissCookieBanners, extractPageDom } from '../extractor/extract.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT_DIR = path.resolve(__dirname, '..');
const LEAN_BIN = path.join(ROOT_DIR, '.lake', 'build', 'bin', 'html2000');
const ASSETS_DIR = process.env.OS9X_ASSET_DIR || path.join(ROOT_DIR, 'out', 'assets');
const IMG_CACHE_DIR = path.join(path.dirname(ASSETS_DIR), 'img_cache');
const PORT = Number(process.env.PORT || 2000);
const HOST = process.env.HOST || '127.0.0.1';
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

// --- Helpers to build ComputedDOM nodes (so even our browser toolbar & portal compile via Lean 4!) ---

function mkStyle(overrides = {}) {
  return {
    display: 'block',
    gridCols: 0,
    boxSizing: 'borderBox',
    widthPx: null,
    heightPx: null,
    padding: { top: 0, right: 0, bottom: 0, left: 0 },
    margin: { top: 0, right: 0, bottom: 0, left: 0 },
    border: { top: 0, right: 0, bottom: 0, left: 0 },
    borderColor: { r: 0, g: 0, b: 0, a: 0 },
    bgColor: { r: 0, g: 0, b: 0, a: 0 },
    textColor: { r: 0, g: 0, b: 0, a: 255 },
    opacity: 255,
    fontSizePx: 12,
    fontWeight: 400,
    fontItalic: false,
    fontFamily: 'Verdana, Arial, sans-serif',
    textAlign: 'left',
    underline: false,
    preformatted: false,
    gapPx: 0,
    justify: 'start',
    vAlign: 'middle',
    floatSide: null,
    centered: false,
    nowrap: false,
    listStyleNone: false,
    ...overrides,
  };
}

function mkText(value) {
  return { kind: 'text', value: String(value) };
}

function mkElem(tag, props = {}, styleOverrides = {}, children = []) {
  return {
    kind: 'element',
    tag,
    href: null,
    src: null,
    alt: null,
    imgWidth: null,
    imgHeight: null,
    inputType: null,
    inputName: null,
    inputValue: null,
    placeholder: null,
    inputChecked: false,
    formAction: null,
    formMethod: null,
    optionValue: null,
    optionSelected: false,
    buttonType: null,
    colspan: 1,
    isOpen: false,
    role: null,
    ...props,
    style: mkStyle(styleOverrides),
    children,
  };
}

function buildChromeBar(currentUrl, statusNote = '') {
  const barBg = { r: 212, g: 208, b: 200, a: 255 }; // Classic Windows 2000 chrome gray (#D4D0C8)
  const borderDark = { r: 128, g: 128, b: 128, a: 255 };
  const btnStyle = {
    display: 'inlineBlock',
    padding: { top: 2, right: 7, bottom: 2, left: 7 },
    border: { top: 1, right: 1, bottom: 1, left: 1 },
    borderColor: borderDark,
    bgColor: { r: 236, g: 233, b: 216, a: 255 },
    textColor: { r: 0, g: 0, b: 0, a: 255 },
    fontSizePx: 11,
    fontWeight: 700,
    nowrap: true,
  };
  const qLinkStyle = {
    display: 'inline',
    textColor: { r: 0, g: 51, b: 153, a: 255 },
    fontSizePx: 11,
    underline: true,
    nowrap: true,
    padding: { top: 0, right: 4, bottom: 0, left: 4 },
  };

  const navButtons = mkElem('div', {}, { display: 'flexRow', gapPx: 4, vAlign: 'middle', nowrap: true }, [
    mkElem('a', { href: '/back' }, btnStyle, [mkText('< Back')]),
    mkElem('a', { href: '/reload' }, btnStyle, [mkText('Reload')]),
    mkElem('a', { href: '/' }, btnStyle, [mkText('Home')]),
  ]);

  const urlForm = mkElem(
    'form',
    { formAction: '/go', formMethod: 'get' },
    { display: 'block', margin: { top: 0, right: 0, bottom: 0, left: 0 } },
    [
      mkElem('div', {}, { display: 'flexRow', gapPx: 4, vAlign: 'middle' }, [
        mkElem('span', {}, { display: 'inline', fontSizePx: 11, fontWeight: 700, nowrap: true }, [mkText('Address:')]),
        mkElem(
          'input',
          { inputType: 'text', inputName: 'u', inputValue: currentUrl || '', placeholder: 'Enter URL or search...' },
          {
            display: 'inlineBlock',
            widthPx: 420,
            padding: { top: 2, right: 4, bottom: 2, left: 4 },
            border: { top: 1, right: 1, bottom: 1, left: 1 },
            borderColor: borderDark,
            bgColor: { r: 255, g: 255, b: 255, a: 255 },
            fontSizePx: 12,
          },
          []
        ),
        mkElem('input', { inputType: 'submit', inputValue: 'Go' }, btnStyle, []),
      ]),
    ]
  );

  const badge = mkElem(
    'span',
    {},
    {
      display: 'inline',
      fontSizePx: 11,
      fontWeight: 700,
      textColor: { r: 0, g: 100, b: 0, a: 255 },
      nowrap: true,
    },
    [mkText(statusNote ? `Lean 4 Verified | ${statusNote}` : 'Lean 4 Verified HTML 4.01')]
  );

  const topRow = mkElem(
    'div',
    {},
    {
      display: 'flexRow',
      justify: 'spaceBetween',
      vAlign: 'middle',
      gapPx: 8,
      padding: { top: 4, right: 8, bottom: 4, left: 8 },
      bgColor: barBg,
    },
    [navButtons, urlForm, badge]
  );

  const bookmarks = [
    ['OS9X GitHub', 'https://github.com/henneberger/os9x'],
    ['DuckDuckGo', 'https://duckduckgo.com/'],
    ['Hacker News', 'https://news.ycombinator.com/'],
    ['Amazon', 'https://www.amazon.com/'],
    ['Wikipedia', 'https://en.wikipedia.org/wiki/Year_2000_problem'],
    ['GitHub (Lean 4)', 'https://github.com/leanprover/lean4'],
    ['MDN <details>', 'https://developer.mozilla.org/en-US/docs/Web/HTML/Reference/Elements/details'],
    ['Lean 4', 'https://lean-lang.org/'],
  ];

  const bmChildren = [
    mkElem('span', {}, { display: 'inline', fontSizePx: 11, fontWeight: 700, nowrap: true }, [mkText('Links:')]),
  ];
  for (const [label, url] of bookmarks) {
    bmChildren.push(mkElem('a', { href: `/go?u=${encodeURIComponent(url)}` }, qLinkStyle, [mkText(label)]));
  }

  const bookmarkRow = mkElem(
    'div',
    {},
    {
      display: 'flexRow',
      gapPx: 6,
      vAlign: 'middle',
      padding: { top: 2, right: 8, bottom: 4, left: 8 },
      bgColor: { r: 232, g: 229, b: 222, a: 255 },
      border: { top: 1, right: 0, bottom: 2, left: 0 },
      borderColor: borderDark,
    },
    bmChildren
  );

  return mkElem('div', {}, { display: 'block', bgColor: barBg }, [topRow, bookmarkRow]);
}

function buildPortalDom() {
  const cardStyle = {
    display: 'block',
    widthPx: 760,
    centered: true,
    margin: { top: 24, right: 0, bottom: 24, left: 0 },
    padding: { top: 20, right: 24, bottom: 20, left: 24 },
    border: { top: 2, right: 2, bottom: 2, left: 2 },
    borderColor: { r: 0, g: 51, b: 153, a: 255 },
    bgColor: { r: 255, g: 255, b: 255, a: 255 },
  };

  const quickCards = [
    ['DuckDuckGo', 'Search the modern web through verified HTML 4.01 forms', 'https://duckduckgo.com/'],
    ['Hacker News', 'Browse tech stories, upvote, and read comment threads', 'https://news.ycombinator.com/'],
    ['Amazon', 'Search products, browse listings, and inspect prices', 'https://www.amazon.com/'],
    ['Wikipedia (Y2K)', 'Long-form articles with floated figures and 1,000+ links', 'https://en.wikipedia.org/wiki/Year_2000_problem'],
    ['GitHub: lean4', 'Repository code tree, commits, and sidebar', 'https://github.com/leanprover/lean4'],
    ['MDN <details>', 'Live verified ES3 Micro-JS disclosure widget', 'https://developer.mozilla.org/en-US/docs/Web/HTML/Reference/Elements/details'],
  ];

  return {
    title: 'HTML2000 - Lean 4 Verified Year 2000 Web Browser',
    url: 'http://localhost:2000/',
    viewportWidth: VIEWPORT.width,
    bodyBg: { r: 236, g: 233, b: 216, a: 255 },
    body: [
      buildChromeBar('', 'Portal Ready'),
      mkElem('div', {}, cardStyle, [
        mkElem(
          'h1',
          {},
          {
            fontSizePx: 26,
            fontWeight: 700,
            fontFamily: 'Georgia, serif',
            textColor: { r: 0, g: 51, b: 153, a: 255 },
            margin: { top: 0, right: 0, bottom: 8, left: 0 },
          },
          [mkText('HTML2000 Verified Web Gateway')]
        ),
        mkElem(
          'p',
          {},
          { fontSizePx: 13, margin: { top: 0, right: 0, bottom: 16, left: 0 } },
          [
            mkText(
              'Browse the modern 2026 web through a Lean 4 formally verified HTML 4.01 Transitional + Safe CSS1 + ES3 Micro-JS compiler. Every page, link, form, and button is compiled to strict 7-bit US-ASCII with zero HTML5 or modern CSS.'
            ),
          ]
        ),
        mkElem(
          'form',
          { formAction: '/go', formMethod: 'get' },
          {
            display: 'block',
            padding: { top: 12, right: 12, bottom: 12, left: 12 },
            bgColor: { r: 244, g: 246, b: 250, a: 255 },
            border: { top: 1, right: 1, bottom: 1, left: 1 },
            borderColor: { r: 180, g: 195, b: 220, a: 255 },
            margin: { top: 0, right: 0, bottom: 18, left: 0 },
          },
          [
            mkElem('div', {}, { display: 'flexRow', gapPx: 8, vAlign: 'middle' }, [
              mkElem('span', {}, { fontSizePx: 13, fontWeight: 700, nowrap: true }, [mkText('Search or URL:')]),
              mkElem(
                'input',
                { inputType: 'text', inputName: 'u', placeholder: 'Type a search query or https://...' },
                {
                  display: 'inlineBlock',
                  widthPx: 440,
                  padding: { top: 4, right: 6, bottom: 4, left: 6 },
                  border: { top: 1, right: 1, bottom: 1, left: 1 },
                  borderColor: { r: 120, g: 120, b: 120, a: 255 },
                  bgColor: { r: 255, g: 255, b: 255, a: 255 },
                  fontSizePx: 13,
                },
                []
              ),
              mkElem(
                'input',
                { inputType: 'submit', inputValue: 'Browse' },
                {
                  display: 'inlineBlock',
                  padding: { top: 4, right: 14, bottom: 4, left: 14 },
                  bgColor: { r: 0, g: 51, b: 153, a: 255 },
                  textColor: { r: 255, g: 255, b: 255, a: 255 },
                  fontSizePx: 13,
                  fontWeight: 700,
                },
                []
              ),
            ]),
          ]
        ),
        mkElem(
          'div',
          {},
          { display: 'grid', gridCols: 2, gapPx: 10 },
          quickCards.map(([title, desc, url]) =>
            mkElem(
              'div',
              {},
              {
                padding: { top: 10, right: 12, bottom: 10, left: 12 },
                border: { top: 1, right: 1, bottom: 1, left: 1 },
                borderColor: { r: 204, g: 204, b: 204, a: 255 },
                bgColor: { r: 250, g: 250, b: 248, a: 255 },
              },
              [
                mkElem(
                  'a',
                  { href: `/go?u=${encodeURIComponent(url)}` },
                  { fontSizePx: 14, fontWeight: 700, textColor: { r: 0, g: 51, b: 153, a: 255 }, underline: true },
                  [mkText(title)]
                ),
                mkElem(
                  'p',
                  {},
                  { fontSizePx: 12, textColor: { r: 68, g: 68, b: 68, a: 255 }, margin: { top: 4, right: 0, bottom: 0, left: 0 } },
                  [mkText(desc)]
                ),
              ]
            )
          )
        ),
        mkElem(
          'p',
          {},
          { fontSizePx: 12, textColor: { r: 68, g: 68, b: 68, a: 255 }, margin: { top: 16, right: 0, bottom: 0, left: 0 } },
          [
            mkText('Source code & Lean 4 proofs: '),
            mkElem(
              'a',
              { href: `/go?u=${encodeURIComponent('https://github.com/henneberger/os9x')}` },
              { fontSizePx: 12, textColor: { r: 0, g: 51, b: 153, a: 255 }, underline: true },
              [mkText('github.com/henneberger/os9x')]
            ),
          ]
        ),
      ]),
    ],
  };
}

// --- Compile ComputedDOM JSON through the verified Lean 4 binary ---

function compileWithLean(computedDom) {
  return new Promise((resolve, reject) => {
    const child = spawn(LEAN_BIN, ['--stats-json'], { stdio: ['pipe', 'pipe', 'pipe'] });
    const outChunks = [];
    const errChunks = [];
    child.stdout.on('data', (c) => outChunks.push(c));
    child.stderr.on('data', (c) => errChunks.push(c));
    child.on('error', reject);
    child.on('close', (code) => {
      const stderr = Buffer.concat(errChunks).toString('utf8').trim();
      if (code !== 0) {
        reject(new Error(`html2000 exited with code ${code}: ${stderr}`));
      } else {
        const html = Buffer.concat(outChunks);
        let stats = {};
        try {
          stats = JSON.parse(stderr);
        } catch {
          // ignore non-json stderr
        }
        resolve({ html, stats });
      }
    });
    child.stdin.write(JSON.stringify(computedDom));
    child.stdin.end();
  });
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

const LEGACY_REQUIRED_HTML = `<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>OS9X - Older Browser Required</title>
<style>
  body { margin: 0; background: #e9e7e0; color: #171717; font: 16px/1.5 system-ui, sans-serif; }
  header { display: flex; align-items: baseline; gap: 1rem; padding: .75rem 1rem; border-bottom: 1px solid #94938a; background: #fcfbf6; }
  h1 { margin: 0; font-size: 1.125rem; }
  header a { margin-left: auto; color: #003399; font-size: .9rem; }
  main { max-width: 36rem; margin: 4rem auto; padding: 2rem; background: #fcfbf6; border: 1px solid #94938a; }
  h2 { margin-top: 0; font-size: 1.25rem; }
  a { color: #003399; }
</style>
<header>
  <h1>OS9X</h1>
  <a href="https://github.com/henneberger/os9x" target="_blank" rel="noopener">GitHub</a>
</header>
<main>
  <h2>Older browser required</h2>
  <p>You need an older browser to visit this website.</p>
  <p>OS9X is a plain-HTTP gateway built for classic Mac OS 9, Windows 98, and other vintage browsers (such as Internet Explorer, Netscape, Classilla, WaMCom, iCab, Cyberdog, Mosaic, early Firefox/Safari/Opera, and more).</p>
  <p>Learn more on <a href="https://github.com/henneberger/os9x" target="_blank" rel="noopener">GitHub</a>.</p>
</main>
</html>
`;

function sendLegacyRequired(req, res) {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { Allow: 'GET, HEAD' }).end();
    return;
  }
  const body = Buffer.from(LEGACY_REQUIRED_HTML, 'utf8');
  res.writeHead(200, {
    'Content-Type': 'text/html; charset=utf-8',
    'Content-Length': body.length,
    'Cache-Control': 'no-store',
  });
  if (req.method === 'HEAD') return res.end();
  res.end(body);
}

function classicBrowser(req) {
  const ua = req.headers['user-agent'] ?? '';
  if (/\b(?:Chromium|Chrome|CriOS|Edge|Edg|OPR)\//i.test(ua)) return false;
  if (req.headers['sec-ch-ua'] || req.headers['sec-fetch-mode']) return false;
  // Classic Mac OS (System 7 / Mac OS 8 / Mac OS 9) platform tokens and dedicated vintage browsers.
  if (
    /\b(?:Mac_PowerPC|Mac_68000|Mac_68K|PPC Mac OS(?!\s*X)\b|Mac OS [6-9]\b|Macintosh;[^)]*\b(?:68K|PPC)\b(?!\s*Mac OS X))/i.test(ua) ||
    /\b(?:Classilla|WaMCom|Cyberdog|MacWeb|WannaBe|NCSA[_ ]Mosaic|Spyglass|HotJava|Amaya|NetPositive|WebPositive|TenFourFox|InterWebPPC|AquaFox|Shiira|IBrowse|AWeb|Voyager|(?:xChaos_)?Arachne|Dillo|NetSurf|K-Meleon|Galeon|Phoenix|Firebird|Beonex|AvantGo|Blazer|Xiino|DreamPassport|PlanetWeb|Lynx|ELinks|Links|w3m)\b/i.test(ua) ||
    /^Mozilla\/[1-4](?:\.|\b)/i.test(ua) ||
    /\brv:[01]\.\d+.*\bGecko\//i.test(ua)
  ) {
    return true;
  }
  const versionedBrowsers = [
    [/\bMSIE (\d+)/i, 8],
    [/\bFirefox\/(\d+)/i, 3],
    [/\bNetscape(?:6)?\/(\d+)/i, 9],
    [/\bCamino\/(\d+)/i, 2],
    [/\bSeaMonkey\/(\d+)/i, 2],
    [/\biCab[ /](\d+)/i, 4],
    [/\bOpera[ /](?:9\.80\b.*\bVersion\/)?(\d+)/i, 12],
    [/\bSafari\/(\d+)/i, 531],
    [/\bKonqueror\/(\d+)/i, 4],
    [/\bOmniWeb\/v?(\d+)/i, 622],
  ];
  return versionedBrowsers.some(([pattern, max]) => {
    const match = ua.match(pattern);
    return match && Number(match[1]) <= max;
  });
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

function normalizeUserUrl(raw) {
  const trimmed = (raw || '').trim();
  if (!trimmed) return null;
  if (/^https?:\/\//i.test(trimmed) || (!/\s/.test(trimmed) && trimmed.includes('.'))) {
    let url;
    try {
      url = new URL(/^https?:\/\//i.test(trimmed) ? trimmed : `https://${trimmed}`);
    } catch {
      throw Object.assign(new Error('Enter a valid web address.'), { status: 400 });
    }
    if (url.username || url.password || (LEGACY_ONLY && url.port && !['80', '443'].includes(url.port))) {
      throw Object.assign(new Error('Enter a public web address without credentials.'), { status: 400 });
    }
    return url.href;
  }
  // Otherwise treat it as a DuckDuckGo web search!
  return `https://duckduckgo.com/?q=${encodeURIComponent(trimmed)}`;
}

function readPostBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', (c) => {
      size += c.length;
      if (size > 2 * 1024 * 1024) {
        reject(new Error('Body too large'));
        req.destroy();
        return;
      }
      chunks.push(c);
    });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}

function sendVerifiedHtml(res, html, stats = {}, extraHeaders = {}) {
  res.writeHead(200, {
    'Content-Type': 'text/html; charset=us-ascii',
    'Content-Length': html.length,
    'Cache-Control': 'no-store',
    'X-Html2000-Verified': 'lean4-html401-us-ascii',
    'X-Html2000-Stats': JSON.stringify(stats),
    ...extraHeaders,
  });
  res.end(html);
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

    if (LEGACY_ONLY && RENDER_ROUTES.has(pathname)) {
      const retryAfter = renderRetryAfter(req.socket.remoteAddress);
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
        const controller = new AbortController();
        const timer = setTimeout(() => controller.abort(), 8000);
        const upstream = await fetch(target, {
          signal: controller.signal,
          headers: {
            'User-Agent':
              'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36',
            Accept: 'image/jpeg,image/png,image/gif,*/*;q=0.5',
          },
        });
        clearTimeout(timer);
        if (!upstream.ok) {
          res.writeHead(upstream.status, { 'Content-Type': 'text/plain; charset=us-ascii' });
          res.end('Upstream image error');
          return;
        }
        const rawCt = (upstream.headers.get('content-type') || 'image/jpeg').split(';')[0].trim().toLowerCase();
        let buf = Buffer.from(await upstream.arrayBuffer());
        let ct = detectClassicImageMime(buf);
        if (!ct) {
          // Modern format (WebP, AVIF, SVG, etc.) — transcode to baseline JPEG/PNG for IE5 / OS 9
          try {
            const transcoded = await transcodeToClassicImage(buf, rawCt);
            if (transcoded && transcoded.buf.length > 0) {
              buf = transcoded.buf;
              ct = transcoded.ct;
            } else {
              ct = rawCt;
            }
          } catch {
            ct = rawCt;
          }
        }
        if (buf.length > 0 && buf.length <= 10 * 1024 * 1024) {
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
      const target = normalizeUserUrl(rawU);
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

          // Submit the form cleanly: prefer pressing Enter on filled text input (works great on DDG & Amazon & HN!)
          // or clicking visible submit button if no text input was filled.
          const submitBtn = formLoc
            .locator('button[type="submit"], input[type="submit"], button:not([type])')
            .first();
          let submitted = false;
          if (lastTextInput) {
            await Promise.all([
              p.waitForNavigation({ waitUntil: 'domcontentloaded', timeout: 8000 }).catch(() => {}),
              lastTextInput.press('Enter').catch(() => {}),
            ]);
            submitted = true;
          }
          if (!submitted && (await submitBtn.count()) > 0) {
            await Promise.all([
              p.waitForNavigation({ waitUntil: 'domcontentloaded', timeout: 8000 }).catch(() => {}),
              submitBtn.click({ timeout: 4000 }).catch(() => {}),
            ]);
            submitted = true;
          }
          if (!submitted) {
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
    console.error('[proxy] Error:', err);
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

const portal = await compileWithLean(buildPortalDom());
browser = await chromium.launch({
  executablePath: CHROME_PATH,
  headless: true,
  chromiumSandbox: LEGACY_ONLY,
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
server.listen(PORT, HOST, () => {
  console.log(`[html2000-proxy] Listening on http://${HOST}:${PORT}/`);
  console.log(`[html2000-proxy] Lean 4 verified compiler: ${LEAN_BIN}`);
  console.log('[html2000-proxy] Chromium warmed');
});
