#!/usr/bin/env node
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { chromium } from 'playwright-core';
export { chromium };

export const CHROME_PATH = process.env.CHROME_PATH || (process.platform === 'darwin'
  ? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
  : undefined);
import { VIEWPORT } from './viewport.mjs';
export { VIEWPORT };

function usage() {
  console.error('Usage: node extract.mjs <url> <outJsonPath> <beforePngPath>');
  process.exit(1);
}

export async function dismissCookieBanners(page) {
  try {
    const clicked = await page.evaluate(() => {
      const acceptRe = /^(accept( all)?|i agree|agree|allow( all)?|got it|ok|dismiss|close|reject all)$/i;
      const containers = document.querySelectorAll(
        '#onetrust-banner-sdk, [id*="cookie" i], [class*="cookie" i], [id*="consent" i], [class*="consent" i], [aria-label*="cookie" i]'
      );
      for (const container of containers) {
        const rect = container.getBoundingClientRect();
        if (rect.width === 0 || rect.height === 0) continue;
        const buttons = container.querySelectorAll(
          'button, a[role="button"], input[type="button"], input[type="submit"]'
        );
        for (const btn of buttons) {
          const bRect = btn.getBoundingClientRect();
          if (bRect.width === 0 || bRect.height === 0) continue;
          const label = (btn.innerText || btn.value || btn.getAttribute('aria-label') || '').trim();
          if (acceptRe.test(label)) {
            btn.click();
            return true;
          }
        }
      }
      return false;
    });
    if (clicked) {
      await page.waitForTimeout(300);
    }
  } catch {
    // Ignore errors from optional cookie dismissal
  }
}

function writeAssetFiles(pngAssets, targetAssetsDir, assetUrlPrefix = 'assets/') {
  fs.mkdirSync(targetAssetsDir, { recursive: true });
  const keyToRelPath = new Map();
  for (const [key, entry] of Object.entries(pngAssets || {})) {
    if (!entry || typeof entry.dataUrl !== 'string') continue;
    const match = entry.dataUrl.match(/^data:image\/png;base64,(.+)$/);
    if (!match) continue;
    const buf = Buffer.from(match[1], 'base64');
    if (buf.length === 0) continue;
    const hash12 = crypto.createHash('sha256').update(buf).digest('hex').slice(0, 12);
    const prefix = entry.prefix === 'img' ? 'img' : entry.prefix === 'css' ? 'css' : entry.prefix === 'bg' ? 'bg' : 'svg';
    const filename = `${prefix}_${hash12}.png`;
    const filePath = path.join(targetAssetsDir, filename);
    if (!fs.existsSync(filePath)) {
      fs.writeFileSync(filePath, buf);
    }
    keyToRelPath.set(key, `${assetUrlPrefix}${filename}`);
  }
  return keyToRelPath;
}

function rewriteAssetSrcs(nodes, keyToRelPath) {
  if (!Array.isArray(nodes)) return;
  for (const node of nodes) {
    if (!node || node.kind !== 'element') continue;
    if (typeof node.src === 'string' && node.src.startsWith('__W2K_ASSET__:')) {
      const key = node.src.slice('__W2K_ASSET__:'.length);
      const rel = keyToRelPath.get(key);
      node.src = rel || null;
    }
    if (node.style && typeof node.style.bgImage === 'string' && node.style.bgImage.startsWith('__W2K_ASSET__:')) {
      const key = node.style.bgImage.slice('__W2K_ASSET__:'.length);
      const rel = keyToRelPath.get(key);
      node.style.bgImage = rel || null;
    }
    if (Array.isArray(node.children)) {
      rewriteAssetSrcs(node.children, keyToRelPath);
    }
  }
}

export async function extractPageDom(page, opts = {}) {
  const viewportWidth = opts.viewportWidth || VIEWPORT.width;
  const proxyMode = Boolean(opts.proxyMode);
  const captureTabs = opts.captureTabs !== false;
  const targetAssetsDir = opts.assetsDir;
  const assetUrlPrefix = opts.assetUrlPrefix ?? 'assets/';

  // Promote photo-overlay cards (where a full-bleed <img>/<video> sits behind overlay text)
  // into pure 1996 CSS1 `background-image: url(...)` assets with zero text baked in!
  const bgCardAssets = {};
  if (targetAssetsDir) {
    try {
      const taggedCards = await page.evaluate((vpW) => {
        // Clear any stale tags
        for (const old of document.querySelectorAll('[data-w2k-bgcard]')) old.removeAttribute('data-w2k-bgcard');
        for (const old of document.querySelectorAll('[data-w2k-bgmedia]')) old.removeAttribute('data-w2k-bgmedia');

        const mediaEls = Array.from(document.querySelectorAll('img, video'));
        const candidates = [];
        for (const m of mediaEls) {
          const mcs = getComputedStyle(m);
          if (mcs.display === 'none' || mcs.visibility === 'hidden' || parseFloat(mcs.opacity) === 0) continue;
          const mr = m.getBoundingClientRect();
          if (mr.width < 160 || mr.height < 220 || mr.width > 650 || mr.height > 600) continue;
          if (mr.top < 0 || mr.top > 850 || mr.left < -8 || mr.left >= vpW - 60) continue;

          // Walk up to find the tightest card ancestor that owns BOTH this full-bleed media AND overlay text
          let cur = m.parentElement;
          let bestCard = null;
          let hops = 0;
          while (cur && cur !== document.body && hops < 10) {
            const cr = cur.getBoundingClientRect();
            const fitsCard =
              cr.width >= mr.width - 12 &&
              cr.width <= mr.width + 40 &&
              cr.height >= mr.height - 12 &&
              cr.height <= mr.height + 40;
            if (fitsCard) {
              const txt = (cur.innerText || '').replace(/\s+/g, ' ').trim();
              if (txt.length >= 8 && !/^pause$/i.test(txt)) {
                bestCard = cur;
                break;
              }
            }
            cur = cur.parentElement;
            hops++;
          }
          if (bestCard) {
            candidates.push({ card: bestCard, media: m, rect: bestCard.getBoundingClientRect() });
          }
        }

        // Deduplicate by card element (and avoid nesting one promoted card inside another)
        const chosen = [];
        for (const cand of candidates) {
          if (chosen.some((c) => c.card === cand.card)) continue;
          if (chosen.some((c) => c.card.contains(cand.card) || cand.card.contains(c.card))) continue;
          chosen.push(cand);
          if (chosen.length >= 6) break;
        }

        const out = [];
        chosen.forEach((c, idx) => {
          const id = `bg${idx}`;
          c.card.setAttribute('data-w2k-bgcard', id);
          const cr = c.card.getBoundingClientRect();
          // Tag all full-bleed background <img>/<video> inside this card (or its enclosing <li> slide)
          // so duplicate poster/video siblings are never emitted below the card!
          const mediaScope = c.card.closest('li') || c.card;
          for (const m of mediaScope.querySelectorAll('img, video')) {
            const mr = m.getBoundingClientRect();
            if (mr.width >= cr.width * 0.7 && mr.height >= cr.height * 0.65) {
              m.setAttribute('data-w2k-bgmedia', id);
            }
          }
          const visLeft = Math.max(0, Math.round(cr.left));
          const visW = Math.min(Math.round(cr.width), vpW - visLeft);
          out.push({ id, x: visLeft, y: Math.max(0, Math.round(cr.top)), w: visW, h: Math.round(cr.height), clipped: visW < Math.round(cr.width) - 8 });
        });
        return out;
      }, viewportWidth);

      for (const cardInfo of taggedCards) {
        try {
          // Temporarily hide non-media text overlay elements inside the card so the screenshot
          // captures ONLY the clean background photo / video frame (zero baked-in text!)
          await page.evaluate((id) => {
            const card = document.querySelector(`[data-w2k-bgcard="${id}"]`);
            if (!card) return;
            const mediaNodes = new Set(Array.from(card.querySelectorAll(`[data-w2k-bgmedia="${id}"]`)));
            const keepAncestors = new Set();
            for (const m of mediaNodes) {
              let p = m;
              while (p && p !== card) {
                keepAncestors.add(p);
                p = p.parentElement;
              }
            }
            for (const el of card.querySelectorAll('*')) {
              if (!mediaNodes.has(el) && !keepAncestors.has(el)) {
                el.setAttribute('data-w2k-prev-vis', el.style.visibility || '');
                el.style.visibility = 'hidden';
              }
            }
          }, cardInfo.id);

          const buf = await page.screenshot({
            type: 'png',
            clip: { x: cardInfo.x, y: cardInfo.y, width: Math.max(1, cardInfo.w), height: Math.max(1, cardInfo.h) },
            timeout: 3000,
          });

          await page.evaluate((id) => {
            const card = document.querySelector(`[data-w2k-bgcard="${id}"]`);
            if (!card) return;
            for (const el of card.querySelectorAll('[data-w2k-prev-vis]')) {
              el.style.visibility = el.getAttribute('data-w2k-prev-vis') || '';
              el.removeAttribute('data-w2k-prev-vis');
            }
          }, cardInfo.id);

          if (buf && buf.length > 0) {
            const hash12 = crypto.createHash('sha256').update(buf).digest('hex').slice(0, 12);
            const filename = `bg_${hash12}.png`;
            fs.mkdirSync(targetAssetsDir, { recursive: true });
            const filePath = path.join(targetAssetsDir, filename);
            if (!fs.existsSync(filePath)) {
              fs.writeFileSync(filePath, buf);
            }
            bgCardAssets[cardInfo.id] = { url: `${assetUrlPrefix}${filename}`, w: cardInfo.w, h: cardInfo.h, clipped: cardInfo.clipped };
          }
        } catch {
          await page.evaluate((id) => {
            const card = document.querySelector(`[data-w2k-bgcard="${id}"]`);
            if (!card) return;
            for (const el of card.querySelectorAll('[data-w2k-prev-vis]')) {
              el.style.visibility = el.getAttribute('data-w2k-prev-vis') || '';
              el.removeAttribute('data-w2k-prev-vis');
            }
          }, cardInfo.id).catch(() => {});
        }
      }
    } catch {
      // Ignore optional bg card promotion errors
    }
  }

  // Capture a quick in-memory backdrop snapshot so text overlaid on cross-origin photos/videos
  // (where CSS background-color is transparent) can inherit its real rendered backdrop color!
  let backdropPngB64 = null;
  try {
    const snapBuf = await page.screenshot({ fullPage: false, type: 'jpeg', quality: 60 });
    backdropPngB64 = snapBuf.toString('base64');
  } catch {
    backdropPngB64 = null;
  }

  const { computedDom, pngAssets } = await page.evaluate(
    async ({ viewportWidth, proxyMode, captureTabs, backdropPngB64, bgCardAssets }) => {
      let backdropCtx = null;
      let backdropW = 0;
      let backdropH = 0;
      if (backdropPngB64) {
        try {
          const bim = await new Promise((resolve) => {
            const im = new Image();
            im.onload = () => resolve(im);
            im.onerror = () => resolve(null);
            im.src = 'data:image/jpeg;base64,' + backdropPngB64;
          });
          if (bim && bim.width > 0 && bim.height > 0) {
            const bc = document.createElement('canvas');
            bc.width = bim.width;
            bc.height = bim.height;
            backdropCtx = bc.getContext('2d', { willReadFrequently: true });
            backdropCtx.drawImage(bim, 0, 0);
            backdropW = bim.width;
            backdropH = bim.height;
          }
        } catch {
          backdropCtx = null;
        }
      }
      function sampleBackdropColor(rect) {
        if (!backdropCtx || !rect || rect.width < 20 || rect.height < 16) return null;
        const sx = Math.max(0, Math.min(backdropW - 1, Math.round(rect.left + Math.min(12, rect.width * 0.15))));
        const sy = Math.max(0, Math.min(backdropH - 1, Math.round(rect.top + Math.min(12, rect.height * 0.15))));
        if (sy >= backdropH || sx >= backdropW || rect.top < 0 || rect.top >= backdropH) return null;
        try {
          const px = backdropCtx.getImageData(sx, sy, 1, 1).data;
          return { r: px[0], g: px[1], b: px[2], a: 255 };
        } catch {
          return null;
        }
      }
      const MAX_DEPTH = 40;
      const MAX_NODES = 8000;
      const MAX_UNIQUE_SVGS = 80;
      const MAX_UNIQUE_IMGS = 80;
      let nodeCount = 0;
      let formSeq = 0;
      let fieldSeq = 0;
      let clickSeq = 0;

      const SKIP_TAGS = new Set([
        'script', 'style', 'noscript', 'template', 'link', 'meta', 'head',
        'iframe', 'object', 'embed', 'audio', 'canvas', 'map',
        'area', 'source', 'track', 'param', 'title', 'base'
      ]);

      const VOID_TAGS = new Set(['img', 'br', 'hr', 'input', 'wbr']);

      const INLINE_TEXT_TAGS = new Set([
        'span', 'a', 'strong', 'em', 'b', 'i', 'u', 's', 'small', 'big',
        'code', 'kbd', 'samp', 'var', 'abbr', 'cite', 'q', 'sub', 'sup',
        'mark', 'time', 'label', 'del', 'ins', 'dfn', 'bdi', 'bdo', 'wbr'
      ]);

      const SVG_NON_SHAPE_TAGS = new Set([
        'defs', 'lineargradient', 'radialgradient', 'stop', 'clippath',
        'mask', 'filter', 'pattern', 'title', 'desc', 'metadata', 'style', 'script'
      ]);

      // Color parsing with fast-path for rgb/rgba and 1x1 canvas fallback for CSS Color 4
      const colorCache = new Map();
      let colorCtx = null;
      function getColorCtx() {
        if (!colorCtx) {
          const c = document.createElement('canvas');
          c.width = 1;
          c.height = 1;
          colorCtx = c.getContext('2d', { willReadFrequently: true });
        }
        return colorCtx;
      }

      function clampByte(n) {
        if (!Number.isFinite(n)) return 0;
        return Math.max(0, Math.min(255, Math.round(n)));
      }

      function parseColor(str) {
        if (!str || str === 'transparent' || str === 'none') {
          return { r: 0, g: 0, b: 0, a: 0 };
        }
        const cached = colorCache.get(str);
        if (cached) return { ...cached };

        let res = null;
        const m = str.match(
          /^rgba?\(\s*([\d.]+)\s*[,\s]\s*([\d.]+)\s*[,\s]\s*([\d.]+)(?:\s*[,/]\s*([\d.]+)(%?))?\s*\)$/i
        );
        if (m) {
          const r = clampByte(parseFloat(m[1]));
          const g = clampByte(parseFloat(m[2]));
          const b = clampByte(parseFloat(m[3]));
          let a = 255;
          if (m[4] !== undefined) {
            const rawA = parseFloat(m[4]);
            a = clampByte(m[5] === '%' ? (rawA / 100) * 255 : rawA * 255);
          }
          res = { r, g, b, a };
        } else {
          try {
            const ctx = getColorCtx();
            ctx.clearRect(0, 0, 1, 1);
            ctx.fillStyle = 'rgba(0,0,0,0)';
            ctx.fillStyle = str;
            ctx.fillRect(0, 0, 1, 1);
            const data = ctx.getImageData(0, 0, 1, 1).data;
            res = { r: data[0], g: data[1], b: data[2], a: data[3] };
          } catch {
            res = { r: 0, g: 0, b: 0, a: 0 };
          }
        }
        colorCache.set(str, res);
        return { ...res };
      }

      function parsePx(str, maxVal = 160) {
        if (!str || str === 'auto' || str === 'normal' || str === 'none') return 0;
        const v = parseFloat(str);
        if (!Number.isFinite(v) || v <= 0) return 0;
        return Math.min(maxVal, Math.round(v));
      }

      function parseFontWeight(str) {
        if (!str) return 400;
        if (str === 'normal') return 400;
        if (str === 'bold') return 700;
        const n = parseInt(str, 10);
        if (!Number.isFinite(n)) return 400;
        return Math.max(100, Math.min(900, n));
      }

      function mapTextAlign(str) {
        if (!str) return 'left';
        const s = str.toLowerCase();
        if (s === 'center' || s === '-webkit-center') return 'center';
        if (s === 'right' || s === 'end' || s === '-webkit-right') return 'right';
        return 'left';
      }

      function mapJustify(str) {
        if (!str) return 'start';
        const s = str.toLowerCase();
        if (s.includes('space-between') || s.includes('space-around') || s.includes('space-evenly')) {
          return 'spaceBetween';
        }
        if (s.includes('center')) return 'center';
        if (s.includes('flex-end') || s === 'end' || s.includes('right')) return 'end';
        return 'start';
      }

      function mapVAlign(tag, cs, display) {
        let raw = '';
        if (display === 'flexRow' || display === 'flexCol' || display === 'grid') {
          raw = (cs.alignItems || '').toLowerCase();
        } else if (display === 'tableCell' || tag === 'td' || tag === 'th') {
          raw = (cs.verticalAlign || '').toLowerCase();
        }
        if (raw.includes('center') || raw === 'middle') return 'middle';
        if (raw.includes('flex-end') || raw === 'end' || raw === 'bottom') return 'bottom';
        return 'top';
      }

      function mapFloatSide(cs) {
        const f = (cs.float || '').toLowerCase();
        if (f === 'left') return 'left';
        if (f === 'right') return 'right';
        return null;
      }

      function isHiddenByStyle(cs) {
        if (!cs) return true;
        if (cs.display === 'none') return true;
        if (cs.visibility === 'hidden' || cs.visibility === 'collapse') return true;
        const op = parseFloat(cs.opacity);
        if (Number.isFinite(op) && op <= 0) return true;
        return false;
      }

      function isClippedByOverflowAncestor(el, rect) {
        if (rect.width <= 0 || rect.height <= 0) return false;
        let cur = el.parentElement;
        let hops = 0;
        while (cur && cur !== document.body && cur !== document.documentElement && hops < 8) {
          const acs = getComputedStyle(cur);
          const ox = (acs.overflowX || acs.overflow || '').toLowerCase();
          const oy = (acs.overflowY || acs.overflow || '').toLowerCase();
          if (ox === 'hidden' || ox === 'clip' || oy === 'hidden' || oy === 'clip') {
            const ar = cur.getBoundingClientRect();
            if (ar.width > 0 && ar.height > 0) {
              if ((oy === 'hidden' || oy === 'clip') && (rect.top >= ar.bottom - 2 || rect.bottom <= ar.top + 2)) {
                return true;
              }
              if ((ox === 'hidden' || ox === 'clip') && (rect.left >= ar.right - 2 || rect.right <= ar.left + 2)) {
                return true;
              }
            }
          }
          cur = cur.parentElement;
          hops++;
        }
        return false;
      }

      function isVisuallyHidden(el, cs, rect) {
        if (rect.width > 0 && rect.height > 0 && (rect.right <= -4 || (rect.left >= viewportWidth - 60 && !el.hasAttribute('data-w2k-bgcard')))) {
          return true;
        }
        if (isClippedByOverflowAncestor(el, rect)) {
          return true;
        }
        // Pure CSS2/CSS3 clip / clip-path zero-area hiding (even when layout rect > 1px)
        if (cs.clip && cs.clip !== 'auto') {
          const cm = cs.clip.match(/rect\(\s*([-\d.]+)px[,\s]+([-\d.]+)px[,\s]+([-\d.]+)px[,\s]+([-\d.]+)px\s*\)/i);
          if (cm) {
            const cTop = parseFloat(cm[1]);
            const cRight = parseFloat(cm[2]);
            const cBottom = parseFloat(cm[3]);
            const cLeft = parseFloat(cm[4]);
            if (cRight - cLeft <= 1 || cBottom - cTop <= 1) {
              return true;
            }
          }
        }
        if (cs.clipPath && cs.clipPath !== 'none') {
          if (/inset\(\s*(50%|100%)/i.test(cs.clipPath) || /polygon\(\s*0/i.test(cs.clipPath)) {
            return true;
          }
        }
        if (
          rect.width <= 1 &&
          rect.height <= 1 &&
          (cs.overflow === 'hidden' ||
            cs.overflowX === 'hidden' ||
            cs.overflowY === 'hidden' ||
            (cs.clip && cs.clip !== 'auto') ||
            (cs.clipPath && cs.clipPath !== 'none'))
        ) {
          return true;
        }
        if (
          (cs.position === 'fixed' || cs.position === 'absolute') &&
          (rect.right <= 0 || rect.left >= viewportWidth + 50 || rect.bottom <= 0)
        ) {
          return true;
        }
        if (
          rect.width === 0 &&
          rect.height === 0 &&
          (cs.overflow === 'hidden' || cs.overflowX === 'hidden' || cs.overflowY === 'hidden')
        ) {
          return true;
        }
        return false;
      }

      function isDecorativeAbsoluteOrFixed(el, cs, rect) {
        if (cs.position !== 'absolute' && cs.position !== 'fixed') return false;
        const tag = el.tagName.toLowerCase();
        if (tag === 'img' || tag === 'svg' || tag === 'input' || tag === 'button') return false;
        if (tag === 'header' || tag === 'nav') return false;

        const text = (el.innerText || el.textContent || '').trim();
        const hasImg = Boolean(el.querySelector('img'));

        // Skip empty fixed scrollbars / dock markers / backdrop overlays
        if (cs.position === 'fixed') {
          if (!text && !hasImg) return true;
          if (rect.top > 180 && (rect.height < 120 || rect.width < 360)) return true;
          return false;
        }

        // For position: absolute, skip floating tooltip/popover/flyout overlays that don't occupy flow space
        const idAndClass = `${el.id || ''} ${typeof el.className === 'string' ? el.className : ''}`.toLowerCase();
        if (
          cs.position === 'absolute' &&
          /(tooltip|flyout|popover)/i.test(idAndClass) &&
          rect.width <= 380 &&
          rect.height <= 280
        ) {
          return true;
        }

        // For position: absolute, skip large textless decorative background/blur/shade layers
        if (!text && !hasImg && (rect.width > 120 || rect.height > 80)) {
          return true;
        }
        return false;
      }

      function resolveUrl(raw) {
        if (!raw) return null;
        const trimmed = raw.trim();
        if (!trimmed) return null;
        try {
          return new URL(trimmed, document.baseURI).href;
        } catch {
          return null;
        }
      }

      // --- Phase A: Rasterize inline <svg> and modern <img> (.svg/.webp/.avif) to PNGs ---
      const svgAssetMap = new WeakMap();
      const imgAssetMap = new WeakMap();
      const cssIconAssetMap = new WeakMap();
      const pngAssets = {};
      const svgDedup = new Map();
      const imgDedup = new Map();
      const cssIconDedup = new Map();
      let uniqueSvgCount = 0;
      let uniqueImgCount = 0;
      let uniqueCssIconCount = 0;
      let assetSeq = 0;
      const MAX_UNIQUE_CSS_ICONS = 60;

      function loadImageWithTimeout(src, timeoutMs = 500) {
        return new Promise((resolve) => {
          const img = new Image();
          let done = false;
          const finish = (val) => {
            if (done) return;
            done = true;
            clearTimeout(timer);
            resolve(val);
          };
          const timer = setTimeout(() => finish(null), timeoutMs);
          img.onload = () => finish(img);
          img.onerror = () => finish(null);
          img.src = src;
        });
      }

      function isEligibleInlineSvg(svg, cs, rect) {
        if (isHiddenByStyle(cs)) return false;
        if (isVisuallyHidden(svg, cs, rect)) return false;
        if (rect.width < 8 || rect.height < 8) return false;
        if (rect.width > 850 || rect.height > 360) return false;
        if (cs.position === 'fixed') return false;
        if (cs.position === 'absolute' && rect.width > 500 && rect.height > 200) return false;
        return true;
      }

      function serializeSvgWithComputedColors(svg, cs, w, h) {
        const clone = svg.cloneNode(true);
        for (const bad of clone.querySelectorAll('script')) {
          bad.remove();
        }

        // Inline external <use href="#id"> symbols if referenced from elsewhere in document
        const uses = clone.querySelectorAll('use');
        if (uses.length > 0) {
          let defs = clone.querySelector('defs');
          const rootNode = svg.getRootNode();
          for (const useEl of uses) {
            const href = useEl.getAttribute('href') || useEl.getAttribute('xlink:href') || '';
            if (href.startsWith('#') && href.length > 1) {
              const refId = href.slice(1);
              if (!clone.querySelector(`[id="${CSS.escape(refId)}"]`)) {
                const target =
                  (rootNode && typeof rootNode.getElementById === 'function'
                    ? rootNode.getElementById(refId)
                    : null) || document.getElementById(refId);
                if (target) {
                  if (!defs) {
                    defs = document.createElementNS('http://www.w3.org/2000/svg', 'defs');
                    clone.insertBefore(defs, clone.firstChild);
                  }
                  defs.appendChild(target.cloneNode(true));
                }
              }
            }
          }
        }

        clone.setAttribute('xmlns', 'http://www.w3.org/2000/svg');
        clone.setAttribute('xmlns:xlink', 'http://www.w3.org/1999/xlink');
        clone.setAttribute('width', String(w));
        clone.setAttribute('height', String(h));

        if (!clone.getAttribute('viewBox')) {
          const vb = svg.viewBox && svg.viewBox.baseVal;
          if (vb && vb.width > 0 && vb.height > 0) {
            clone.setAttribute('viewBox', `${vb.x} ${vb.y} ${vb.width} ${vb.height}`);
          } else {
            const attrW = parseFloat(svg.getAttribute('width') || '');
            const attrH = parseFloat(svg.getAttribute('height') || '');
            if (Number.isFinite(attrW) && attrW > 0 && Number.isFinite(attrH) && attrH > 0) {
              clone.setAttribute('viewBox', `0 0 ${attrW} ${attrH}`);
            } else {
              clone.setAttribute('viewBox', `0 0 ${w} ${h}`);
            }
          }
        }

        const rootColor = cs.color || 'rgb(0, 0, 0)';
        clone.setAttribute('color', rootColor);
        clone.style.color = rootColor;

        const rootRawFill = svg.getAttribute('fill') || '';
        if (!rootRawFill.includes('url(') && cs.fill) {
          clone.setAttribute('fill', cs.fill);
          if (clone.style.fill) clone.style.fill = cs.fill;
        }
        const rootRawStroke = svg.getAttribute('stroke') || '';
        if (!rootRawStroke.includes('url(') && cs.stroke && cs.stroke !== 'none') {
          clone.setAttribute('stroke', cs.stroke);
          if (clone.style.stroke) clone.style.stroke = cs.stroke;
        }

        const origEls = svg.querySelectorAll('*');
        const cloneEls = clone.querySelectorAll('*');
        if (origEls.length === cloneEls.length) {
          for (let i = 0; i < origEls.length; i++) {
            const o = origEls[i];
            const c = cloneEls[i];
            const otag = o.tagName.toLowerCase();
            if (SVG_NON_SHAPE_TAGS.has(otag)) continue;
            const ocs = getComputedStyle(o);
            if (ocs.display === 'none' || ocs.visibility === 'hidden') {
              c.setAttribute('display', 'none');
              continue;
            }
            if (ocs.color) {
              c.setAttribute('color', ocs.color);
              if (c.style && c.style.color) c.style.color = ocs.color;
            }
            const rawFill = o.getAttribute('fill') || '';
            if (!rawFill.includes('url(')) {
              if (ocs.fill && ocs.fill !== 'none') {
                c.setAttribute('fill', ocs.fill);
                if (c.style && c.style.fill) c.style.fill = ocs.fill;
              } else if (ocs.fill === 'none') {
                c.setAttribute('fill', 'none');
                if (c.style && c.style.fill) c.style.fill = 'none';
              }
            }
            const rawStroke = o.getAttribute('stroke') || '';
            if (!rawStroke.includes('url(') && ocs.stroke && ocs.stroke !== 'none') {
              c.setAttribute('stroke', ocs.stroke);
              if (c.style && c.style.stroke) c.style.stroke = ocs.stroke;
              if (ocs.strokeWidth && ocs.strokeWidth !== '1px') {
                c.setAttribute('stroke-width', ocs.strokeWidth);
              }
              if (ocs.strokeLinecap && ocs.strokeLinecap !== 'butt') {
                c.setAttribute('stroke-linecap', ocs.strokeLinecap);
              }
              if (ocs.strokeLinejoin && ocs.strokeLinejoin !== 'miter') {
                c.setAttribute('stroke-linejoin', ocs.strokeLinejoin);
              }
            }
            if (ocs.fillOpacity && ocs.fillOpacity !== '1') {
              c.setAttribute('fill-opacity', ocs.fillOpacity);
            }
            if (ocs.strokeOpacity && ocs.strokeOpacity !== '1') {
              c.setAttribute('stroke-opacity', ocs.strokeOpacity);
            }
            if (ocs.opacity && ocs.opacity !== '1') {
              c.setAttribute('opacity', ocs.opacity);
            }
            if (ocs.fillRule && ocs.fillRule !== 'nonzero') {
              c.setAttribute('fill-rule', ocs.fillRule);
            }
          }
        }

        return new XMLSerializer().serializeToString(clone);
      }

      async function rasterizeSvgElement(svg) {
        if (svgAssetMap.has(svg)) return svgAssetMap.get(svg);
        const cs = getComputedStyle(svg);
        const rect = svg.getBoundingClientRect();
        if (!isEligibleInlineSvg(svg, cs, rect)) return null;

        const w = Math.max(1, Math.round(rect.width));
        const h = Math.max(1, Math.round(rect.height));

        let xml;
        try {
          xml = serializeSvgWithComputedColors(svg, cs, w, h);
        } catch {
          return null;
        }
        if (!xml || xml.length > 250000) return null;

        const dedupKey = `${w}x${h}|${xml}`;
        if (svgDedup.has(dedupKey)) {
          const existingKey = svgDedup.get(dedupKey);
          const entry = { assetKey: existingKey, width: w, height: h };
          svgAssetMap.set(svg, entry);
          return entry;
        }

        if (uniqueSvgCount >= MAX_UNIQUE_SVGS) return null;

        const dataUri = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(xml);
        const img = await loadImageWithTimeout(dataUri, 500);
        if (!img) return null;

        try {
          const canvas = document.createElement('canvas');
          canvas.width = w;
          canvas.height = h;
          const ctx = canvas.getContext('2d');
          ctx.clearRect(0, 0, w, h);
          ctx.drawImage(img, 0, 0, w, h);
          const pngUrl = canvas.toDataURL('image/png');
          if (!pngUrl || !pngUrl.startsWith('data:image/png;base64,')) return null;

          const assetKey = `svg_${assetSeq++}`;
          pngAssets[assetKey] = { prefix: 'svg', dataUrl: pngUrl };
          svgDedup.set(dedupKey, assetKey);
          uniqueSvgCount++;
          const entry = { assetKey, width: w, height: h };
          svgAssetMap.set(svg, entry);
          return entry;
        } catch {
          return null;
        }
      }

      function isModernImageUrl(rawSrc) {
        if (!rawSrc) return false;
        if (/^data:image\/svg\+xml/i.test(rawSrc)) return true;
        if (/^data:image\/(webp|avif)/i.test(rawSrc)) return true;
        return /\.(svg|webp|avif)(\?|#|$)/i.test(rawSrc);
      }

      async function rasterizeModernImgElement(imgEl) {
        if (imgAssetMap.has(imgEl)) return imgAssetMap.get(imgEl);
        const cs = getComputedStyle(imgEl);
        if (isHiddenByStyle(cs)) return null;
        const rect = imgEl.getBoundingClientRect();
        if (rect.width < 2 || rect.height < 2) return null;

        const rawSrc = imgEl.currentSrc || imgEl.src || imgEl.getAttribute('src') || '';
        if (!isModernImageUrl(rawSrc)) return null;
        if (!imgEl.complete || imgEl.naturalWidth === 0) return null;

        const w = Math.max(1, Math.min(1000, Math.round(rect.width)));
        const h = Math.max(1, Math.min(1000, Math.round(rect.height)));

        const dedupKey = `${w}x${h}|${rawSrc}`;
        if (imgDedup.has(dedupKey)) {
          const existingKey = imgDedup.get(dedupKey);
          const entry = { assetKey: existingKey, width: w, height: h };
          imgAssetMap.set(imgEl, entry);
          return entry;
        }

        if (uniqueImgCount >= MAX_UNIQUE_IMGS) return null;

        try {
          const canvas = document.createElement('canvas');
          canvas.width = w;
          canvas.height = h;
          const ctx = canvas.getContext('2d');
          ctx.clearRect(0, 0, w, h);
          ctx.drawImage(imgEl, 0, 0, w, h);
          const pngUrl = canvas.toDataURL('image/png');
          if (!pngUrl || !pngUrl.startsWith('data:image/png;base64,')) return null;

          const assetKey = `img_${assetSeq++}`;
          pngAssets[assetKey] = { prefix: 'img', dataUrl: pngUrl };
          imgDedup.set(dedupKey, assetKey);
          uniqueImgCount++;
          const entry = { assetKey, width: w, height: h };
          imgAssetMap.set(imgEl, entry);
          return entry;
        } catch {
          // Cross-origin image tainted canvas -> fall back gracefully to resolved https:// URL
          return null;
        }
      }

      function extractCssUrl(propVal) {
        if (!propVal || propVal === 'none') return null;
        const m = propVal.match(/url\(\s*["']?([^"')]+)["']?\s*\)/i);
        return m ? resolveUrl(m[1]) || m[1] : null;
      }

      async function rasterizeCssIconElement(el) {
        if (cssIconAssetMap.has(el)) return cssIconAssetMap.get(el);
        const cs = getComputedStyle(el);
        if (isHiddenByStyle(cs)) return null;
        const rect = el.getBoundingClientRect();
        const w = Math.round(rect.width);
        const h = Math.round(rect.height);
        if (w < 6 || h < 6 || w > 180 || h > 64) return null;

        const bef = getComputedStyle(el, '::before');
        let iconUrl = extractCssUrl(cs.backgroundImage);
        let isMask = false;
        let bgCs = cs;
        let tintColor = cs.backgroundColor || cs.color || 'rgb(0,0,0)';
        let drawW = w;
        let drawH = h;

        if (!iconUrl) {
          iconUrl = extractCssUrl(bef.backgroundImage);
          if (iconUrl) {
            bgCs = bef;
            const bw = Math.round(parseFloat(bef.width) || 0);
            const bh = Math.round(parseFloat(bef.height) || 0);
            if (bw >= 6 && bw <= 180) drawW = bw;
            if (bh >= 6 && bh <= 64) drawH = bh;
          }
        }
        if (!iconUrl) {
          iconUrl = extractCssUrl(cs.maskImage || cs.webkitMaskImage);
          if (iconUrl) {
            isMask = true;
            tintColor = cs.backgroundColor && cs.backgroundColor !== 'rgba(0, 0, 0, 0)'
              ? cs.backgroundColor
              : cs.color || 'rgb(0,0,0)';
          }
        }
        if (!iconUrl) {
          iconUrl = extractCssUrl(bef.maskImage || bef.webkitMaskImage);
          if (iconUrl) {
            isMask = true;
            bgCs = bef;
            tintColor = bef.backgroundColor && bef.backgroundColor !== 'rgba(0, 0, 0, 0)'
              ? bef.backgroundColor
              : bef.color || cs.color || 'rgb(0,0,0)';
            const bw = Math.round(parseFloat(bef.width) || 0);
            const bh = Math.round(parseFloat(bef.height) || 0);
            if (bw >= 6 && bw <= 180) drawW = bw;
            if (bh >= 6 && bh <= 64) drawH = bh;
          }
        }
        if (!iconUrl) return null;

        const bgPosX = parseFloat(bgCs.backgroundPositionX) || 0;
        const bgPosY = parseFloat(bgCs.backgroundPositionY) || 0;
        const bgSizeRaw = (bgCs.backgroundSize || 'auto').trim();
        const dedupKey = `${drawW}x${drawH}|${bgPosX},${bgPosY}|${bgSizeRaw}|${isMask ? tintColor : 'bg'}|${iconUrl}`;
        if (cssIconDedup.has(dedupKey)) {
          const existingKey = cssIconDedup.get(dedupKey);
          const entry = { assetKey: existingKey, width: drawW, height: drawH };
          cssIconAssetMap.set(el, entry);
          return entry;
        }
        if (uniqueCssIconCount >= MAX_UNIQUE_CSS_ICONS) return null;

        const img = await new Promise((resolve) => {
          const im = new Image();
          im.crossOrigin = 'anonymous';
          let done = false;
          const finish = (v) => {
            if (done) return;
            done = true;
            clearTimeout(timer);
            resolve(v);
          };
          const timer = setTimeout(() => finish(null), 500);
          im.onload = () => finish(im);
          im.onerror = () => finish(null);
          im.src = iconUrl;
        });
        if (!img) return null;

        try {
          const canvas = document.createElement('canvas');
          canvas.width = drawW;
          canvas.height = drawH;
          const ctx = canvas.getContext('2d');
          ctx.clearRect(0, 0, drawW, drawH);
          const isSprite = !isMask && (bgPosX < -1 || bgPosY < -1 || (img.naturalWidth > drawW * 2 && bgSizeRaw === 'auto'));
          if (isSprite) {
            let sw = img.naturalWidth || drawW;
            let sh = img.naturalHeight || drawH;
            const sm = bgSizeRaw.match(/^([\d.]+)px(?:\s+([\d.]+)px)?$/);
            if (sm) {
              sw = parseFloat(sm[1]);
              sh = sm[2] ? parseFloat(sm[2]) : (img.naturalHeight * (sw / Math.max(1, img.naturalWidth)));
            }
            ctx.drawImage(img, bgPosX, bgPosY, sw, sh);
          } else {
            ctx.drawImage(img, 0, 0, drawW, drawH);
          }
          if (isMask) {
            ctx.globalCompositeOperation = 'source-in';
            ctx.fillStyle = tintColor;
            ctx.fillRect(0, 0, drawW, drawH);
          }
          const pngUrl = canvas.toDataURL('image/png');
          if (!pngUrl || !pngUrl.startsWith('data:image/png;base64,')) return null;

          const assetKey = `css_${assetSeq++}`;
          pngAssets[assetKey] = { prefix: 'css', dataUrl: pngUrl };
          cssIconDedup.set(dedupKey, assetKey);
          uniqueCssIconCount++;
          const entry = { assetKey, width: drawW, height: drawH };
          cssIconAssetMap.set(el, entry);
          return entry;
        } catch {
          return null;
        }
      }

      async function rasterizeMediaInSubtree(root) {
        const svgs = [];
        const imgs = [];
        const cssIcons = [];
        function walk(container) {
          if (!container) return;
          const children = container.children || [];
          for (const child of children) {
            const tag = child.tagName ? child.tagName.toLowerCase() : '';
            if (SKIP_TAGS.has(tag)) continue;
            if (tag === 'svg') {
              svgs.push(child);
              continue;
            }
            if (tag === 'img') {
              imgs.push(child);
            } else if (
              !VOID_TAGS.has(tag) &&
              !child.shadowRoot &&
              child.childElementCount === 0 &&
              (child.textContent || '').trim().length === 0
            ) {
              cssIcons.push(child);
            }
            if (child.shadowRoot) {
              walk(child.shadowRoot);
            }
            walk(child);
          }
        }
        walk(root);

        await Promise.all([
          Promise.all(svgs.map((svg) => rasterizeSvgElement(svg))),
          Promise.all(imgs.map((imgEl) => rasterizeModernImgElement(imgEl))),
          Promise.all(cssIcons.map((iconEl) => rasterizeCssIconElement(iconEl))),
        ]);
      }

      await rasterizeMediaInSubtree(document.body);

      // --- Layout & Flow Child Collection ---
      function collectVisibleFlowChildren(el) {
        const out = [];
        const root = el.shadowRoot || el;
        function visitContainer(container) {
          for (const child of container.children) {
            const tag = child.tagName.toLowerCase();
            if (SKIP_TAGS.has(tag)) continue;
            if (tag === 'slot' && typeof child.assignedElements === 'function') {
              const assigned = child.assignedElements({ flatten: true });
              for (const a of assigned) {
                const atag = a.tagName.toLowerCase();
                if (SKIP_TAGS.has(atag)) continue;
                const acs = getComputedStyle(a);
                if (isHiddenByStyle(acs)) continue;
                if (acs.position === 'absolute' || acs.position === 'fixed') continue;
                if (acs.display === 'contents') {
                  visitContainer(a.shadowRoot || a);
                  continue;
                }
                const arect = a.getBoundingClientRect();
                if (isVisuallyHidden(a, acs, arect)) continue;
                if (atag === 'svg' && !svgAssetMap.has(a)) continue;
                if (arect.width <= 0 && arect.height <= 0) continue;
                out.push({ el: a, rect: arect, cs: acs });
              }
              continue;
            }
            const ccs = getComputedStyle(child);
            if (isHiddenByStyle(ccs)) continue;
            if (ccs.position === 'absolute' || ccs.position === 'fixed') continue;
            if (ccs.display === 'contents') {
              visitContainer(child.shadowRoot || child);
              continue;
            }
            const crect = child.getBoundingClientRect();
            if (isVisuallyHidden(child, ccs, crect)) continue;
            if (tag === 'svg' && !svgAssetMap.has(child)) continue;
            if (crect.width <= 0 && crect.height <= 0) continue;
            out.push({ el: child, rect: crect, cs: ccs });
          }
        }
        visitContainer(root);
        return out;
      }

      function hasDirectNonWhitespaceText(el) {
        const sourceNodes = el.shadowRoot ? el.shadowRoot.childNodes : el.childNodes;
        for (const n of sourceNodes) {
          if (n.nodeType === Node.TEXT_NODE && (n.nodeValue || '').trim().length > 0) {
            return true;
          }
        }
        return false;
      }

      function partitionIntoDisjointColumns(visChildren) {
        if (visChildren.length < 2 || visChildren.length > 6) return null;
        const byLeft = [...visChildren].sort((a, b) => a.rect.left - b.rect.left);
        const columns = [];
        for (const item of byLeft) {
          let matchedCol = null;
          for (const col of columns) {
            const overlap =
              Math.min(item.rect.right, col.maxRight) - Math.max(item.rect.left, col.minLeft);
            const minW = Math.min(item.rect.width, col.maxRight - col.minLeft);
            if (overlap > Math.max(10, minW * 0.35)) {
              matchedCol = col;
              break;
            }
          }
          if (matchedCol) {
            matchedCol.items.push(item);
            matchedCol.minLeft = Math.min(matchedCol.minLeft, item.rect.left);
            matchedCol.maxRight = Math.max(matchedCol.maxRight, item.rect.right);
            matchedCol.minTop = Math.min(matchedCol.minTop, item.rect.top);
            matchedCol.maxBottom = Math.max(matchedCol.maxBottom, item.rect.bottom);
          } else {
            columns.push({
              minLeft: item.rect.left,
              maxRight: item.rect.right,
              minTop: item.rect.top,
              maxBottom: item.rect.bottom,
              items: [item],
            });
          }
        }

        if (columns.length < 2 || columns.length > 4) return null;
        columns.sort((a, b) => a.minLeft - b.minLeft);

        // Ensure columns are horizontally disjoint
        for (let i = 0; i < columns.length - 1; i++) {
          if (columns[i].maxRight > columns[i + 1].minLeft + 16) {
            return null;
          }
        }

        // Check at least two columns overlap vertically and sit side-by-side
        let hasSideBySide = false;
        for (let i = 0; i < columns.length; i++) {
          for (let j = i + 1; j < columns.length; j++) {
            const a = columns[i];
            const b = columns[j];
            const vOverlap = Math.min(a.maxBottom, b.maxBottom) - Math.max(a.minTop, b.minTop);
            if (vOverlap > 60 && Math.abs(a.minLeft - b.minLeft) > 80) {
              hasSideBySide = true;
              break;
            }
          }
          if (hasSideBySide) break;
        }
        if (!hasSideBySide) return null;

        const totalColWidth = columns.reduce((acc, c) => acc + (c.maxRight - c.minLeft), 0);
        if (totalColWidth > viewportWidth + 60) return null;

        // Sort items within each column top-to-bottom
        for (const col of columns) {
          col.items.sort((a, b) => a.rect.top - b.rect.top);
        }

        return columns;
      }

      function sortVisualReadingOrder(visChildren) {
        return [...visChildren].sort((a, b) => {
          if (Math.abs(a.rect.top - b.rect.top) <= 40) {
            return a.rect.left - b.rect.left;
          }
          return a.rect.top - b.rect.top;
        });
      }

      function detectDisplayAndLayout(el, cs, insideClosedDetails) {
        const d = (cs.display || 'block').toLowerCase();
        if (d === 'none') return { display: 'none', gridCols: 0, plan: null };
        if (d === 'table' || d === 'inline-table') return { display: 'table', gridCols: 0, plan: null };
        if (d === 'table-row') return { display: 'tableRow', gridCols: 0, plan: null };
        if (d === 'table-cell') return { display: 'tableCell', gridCols: 0, plan: null };
        if (d === 'list-item') return { display: 'listItem', gridCols: 0, plan: null };
        if (d === 'inline') return { display: 'inline', gridCols: 0, plan: null };
        if (d === 'inline-block') return { display: 'inlineBlock', gridCols: 0, plan: null };

        if (d === 'flex' || d === 'inline-flex' || d === 'grid' || d === 'inline-grid') {
          if (insideClosedDetails) {
            if (d === 'grid' || d === 'inline-grid') {
              const gtc = (cs.gridTemplateColumns || '').trim();
              let cols = 0;
              if (gtc && gtc !== 'none') {
                for (const tok of gtc.split(/\s+/)) {
                  if (/^[\d.]+px$/i.test(tok) && parseFloat(tok) > 0) cols++;
                }
              }
              if (cols >= 2 && el.children.length >= 2) {
                return { display: 'grid', gridCols: Math.min(6, cols), plan: null };
              }
              return { display: 'block', gridCols: 0, plan: null };
            }
            const dir = (cs.flexDirection || 'row').toLowerCase();
            if ((dir === 'row' || dir === 'row-reverse') && el.children.length >= 2) {
              return { display: 'flexRow', gridCols: 0, plan: null };
            }
            return { display: 'flexCol', gridCols: 0, plan: null };
          }

          const visChildren = collectVisibleFlowChildren(el);
          const canReorder = !hasDirectNonWhitespaceText(el);

          // 1. Check 2..4 disjoint side-by-side columns (sidebar + main content, hero 2-col, etc.)
          if (canReorder && visChildren.length >= 2 && visChildren.length <= 4) {
            const cols = partitionIntoDisjointColumns(visChildren);
            if (cols) {
              const allSingle = cols.every((c) => c.items.length === 1);
              if (allSingle) {
                const ordered = cols.map((c) => c.items[0]);
                const gapPx =
                  cols.length >= 2
                    ? Math.max(0, Math.min(60, Math.round(cols[1].minLeft - cols[0].maxRight)))
                    : 0;
                return {
                  display: 'flexRow',
                  gridCols: 0,
                  overrideGapPx: gapPx,
                  plan: { kind: 'sorted', items: ordered, enforceColWidths: true },
                };
              }
              const hasSingle = cols.some((c) => c.items.length === 1);
              const hasMulti = cols.some((c) => c.items.length >= 2);
              if (hasSingle && hasMulti) {
                const gapPx = Math.max(
                  0,
                  Math.min(60, Math.round(cols[1].minLeft - cols[0].maxRight))
                );
                return {
                  display: 'flexRow',
                  gridCols: 0,
                  overrideVAlign: 'top',
                  overrideGapPx: gapPx,
                  plan: { kind: 'columns', columns: cols },
                };
              }
            }
          }

          // 2. Flex containers
          if (d === 'flex' || d === 'inline-flex') {
            const dir = (cs.flexDirection || 'row').toLowerCase();
            if (dir === 'row' || dir === 'row-reverse') {
              if (visChildren.length < 2) {
                return { display: 'flexCol', gridCols: 0, plan: null };
              }
              const rows = [];
              for (const item of visChildren) {
                let placed = false;
                for (const row of rows) {
                  const vOverlap = Math.min(item.rect.bottom, row.bottom) - Math.max(item.rect.top, row.top);
                  const tol = Math.max(12, Math.min(item.rect.height, row.maxHeight) * 0.5);
                  if (vOverlap > 4 || Math.abs(item.rect.top - row.top) <= tol) {
                    row.items.push(item);
                    row.top = Math.min(row.top, item.rect.top);
                    row.bottom = Math.max(row.bottom, item.rect.bottom);
                    row.maxHeight = Math.max(row.maxHeight, item.rect.height);
                    placed = true;
                    break;
                  }
                }
                if (!placed) {
                  rows.push({
                    top: item.rect.top,
                    bottom: item.rect.bottom,
                    maxHeight: item.rect.height,
                    items: [item],
                  });
                }
              }
              let maxPerRow = 0;
              for (const row of rows) {
                if (row.items.length > maxPerRow) maxPerRow = row.items.length;
              }
              if (maxPerRow < 2) {
                return { display: 'flexCol', gridCols: 0, plan: null };
              }
              const widestRow = rows.find((r) => r.items.length === maxPerRow);
              const widestRowSumW = widestRow.items.reduce((acc, i) => acc + i.rect.width, 0);
              if (widestRowSumW > viewportWidth + 40) {
                // Horizontal scrolling carousel / overflowing flex-row -> fit cleanly into viewport
                const avgW = widestRowSumW / widestRow.items.length;
                const fitCols = Math.floor((viewportWidth - 24) / Math.max(1, avgW));
                if (fitCols >= 2) {
                  return {
                    display: 'grid',
                    gridCols: Math.min(6, fitCols),
                    plan: null,
                  };
                }
                return { display: 'flexCol', gridCols: 0, plan: null };
              }
              const sortedLefts = widestRow.items.map((i) => i.rect.left).sort((a, b) => a - b);
              const spread = sortedLefts[sortedLefts.length - 1] - sortedLefts[0];
              if (spread >= 10) {
                if (rows.length > 1) {
                  const ordered = canReorder ? sortVisualReadingOrder(visChildren) : null;
                  return {
                    display: 'grid',
                    gridCols: Math.min(6, maxPerRow),
                    plan: ordered ? { kind: 'sorted', items: ordered, enforceColWidths: false } : null,
                  };
                }
                const needsOrder =
                  canReorder &&
                  (dir === 'row-reverse' ||
                    visChildren.some(
                      (c, idx) => idx > 0 && c.rect.left + 8 < visChildren[idx - 1].rect.left
                    ));
                return {
                  display: 'flexRow',
                  gridCols: 0,
                  plan: needsOrder
                    ? {
                        kind: 'sorted',
                        items: [...visChildren].sort((a, b) => a.rect.left - b.rect.left),
                        enforceColWidths: false,
                      }
                    : null,
                };
              }
              return { display: 'flexCol', gridCols: 0, plan: null };
            }
            return { display: 'flexCol', gridCols: 0, plan: null };
          }

          // 3. CSS Grid containers
          const gtc = (cs.gridTemplateColumns || '').trim();
          let cols = 0;
          if (gtc && gtc !== 'none') {
            for (const tok of gtc.split(/\s+/)) {
              if (/^[\d.]+px$/i.test(tok) && parseFloat(tok) > 0) cols++;
            }
          }
          if (cols >= 2 && visChildren.length >= 2) {
            let maxSideBySide = 1;
            for (let i = 0; i < visChildren.length; i++) {
              let rowPeers = 1;
              for (let j = 0; j < visChildren.length; j++) {
                if (i === j) continue;
                const a = visChildren[i].rect;
                const b = visChildren[j].rect;
                const vOverlap = Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top);
                if (vOverlap > 10 && Math.abs(a.left - b.left) > 20) {
                  rowPeers++;
                }
              }
              if (rowPeers > maxSideBySide) maxSideBySide = rowPeers;
            }
            if (maxSideBySide < 2) {
              return { display: 'block', gridCols: 0, plan: null };
            }

            const ordered = sortVisualReadingOrder(visChildren);
            const effectiveCols = Math.min(6, cols, maxSideBySide);
            let maxGridRowW = 0;
            for (let start = 0; start < ordered.length; start += effectiveCols) {
              const rw = ordered
                .slice(start, start + effectiveCols)
                .reduce((acc, c) => acc + c.rect.width, 0);
              if (rw > maxGridRowW) maxGridRowW = rw;
            }
            if (maxGridRowW > viewportWidth + 40) {
              // Mixed-span CSS Grid (e.g. 3-col product card rows mixed with full-width spanning banners):
              // group children by visual vertical row band and emit multi-item rows as crisp flexRow tables!
              const vRows = [];
              for (const item of ordered) {
                let placed = false;
                for (const vr of vRows) {
                  const vOv = Math.min(item.rect.bottom, vr.bottom) - Math.max(item.rect.top, vr.top);
                  if (vOv > 20 || Math.abs(item.rect.top - vr.top) <= 28) {
                    vr.items.push(item);
                    vr.top = Math.min(vr.top, item.rect.top);
                    vr.bottom = Math.max(vr.bottom, item.rect.bottom);
                    placed = true;
                    break;
                  }
                }
                if (!placed) {
                  vRows.push({ top: item.rect.top, bottom: item.rect.bottom, items: [item] });
                }
              }
              for (const vr of vRows) vr.items.sort((a, b) => a.rect.left - b.rect.left);
              const hasMultiRow = vRows.some(
                (vr) =>
                  vr.items.length >= 2 &&
                  vr.items.length <= 6 &&
                  vr.items.reduce((acc, c) => acc + c.rect.width, 0) <= viewportWidth + 40
              );
              if (hasMultiRow && canReorder) {
                return {
                  display: 'block',
                  gridCols: 0,
                  plan: { kind: 'visualRows', rows: vRows, gapPx: parsePx(cs.columnGap, 40) || parsePx(cs.gap, 40) || 12 },
                };
              }
              return { display: 'block', gridCols: 0, plan: null };
            }

            // If all grid children lie on a single horizontal band (e.g. 6-col footer or nav bar), use flexRow
            const minTop = Math.min(...ordered.map((c) => c.rect.top));
            const maxTop = Math.max(...ordered.map((c) => c.rect.top));
            if (maxTop - minTop <= 40 && ordered.length <= 6) {
              return {
                display: 'flexRow',
                gridCols: 0,
                plan: canReorder
                  ? {
                      kind: 'sorted',
                      items: [...ordered].sort((a, b) => a.rect.left - b.rect.left),
                      enforceColWidths: true,
                    }
                  : null,
              };
            }

            return {
              display: 'grid',
              gridCols: effectiveCols,
              plan: canReorder ? { kind: 'sorted', items: ordered, enforceColWidths: false } : null,
            };
          }

          return { display: 'block', gridCols: 0, plan: null };
        }

        // Classic float-based horizontal card row (e.g. `ul > li { float: left }`):
        // lower cleanly to a single-row HTML 4.01 `flexRow` table so floats never bleed into the next section!
        if (!insideClosedDetails && (d === 'block' || d === 'list-item')) {
          const visChildren = collectVisibleFlowChildren(el);
          if (visChildren.length >= 2 && visChildren.length <= 6) {
            const allFloatedLeft = visChildren.every((c) => (c.cs.float || '').toLowerCase() === 'left');
            if (allFloatedLeft) {
              const minTop = Math.min(...visChildren.map((c) => c.rect.top));
              const maxTop = Math.max(...visChildren.map((c) => c.rect.top));
              const sumW = visChildren.reduce((acc, c) => acc + Math.min(c.rect.width, Math.max(0, viewportWidth - Math.max(0, c.rect.left))), 0);
              if (maxTop - minTop <= 30 && sumW <= viewportWidth + 40) {
                return {
                  display: 'flexRow',
                  gridCols: 0,
                  overrideVAlign: 'top',
                  plan: {
                    kind: 'sorted',
                    items: [...visChildren].sort((a, b) => a.rect.left - b.rect.left),
                    enforceColWidths: true,
                  },
                };
              }
            }
          }
        }

        return { display: 'block', gridCols: 0, plan: null };
      }

      function extractBorder(cs) {
        const sides = [
          ['top', 'borderTopStyle', 'borderTopWidth', 'borderTopColor'],
          ['right', 'borderRightStyle', 'borderRightWidth', 'borderRightColor'],
          ['bottom', 'borderBottomStyle', 'borderBottomWidth', 'borderBottomColor'],
          ['left', 'borderLeftStyle', 'borderLeftWidth', 'borderLeftColor'],
        ];
        const border = { top: 0, right: 0, bottom: 0, left: 0 };
        const borderColors = {
          top: { r: 0, g: 0, b: 0, a: 0 },
          right: { r: 0, g: 0, b: 0, a: 0 },
          bottom: { r: 0, g: 0, b: 0, a: 0 },
          left: { r: 0, g: 0, b: 0, a: 0 },
        };
        let borderColor = { r: 0, g: 0, b: 0, a: 0 };
        let pickedColor = false;

        for (const [key, styleProp, widthProp, colorProp] of sides) {
          const st = cs[styleProp];
          if (!st || st === 'none' || st === 'hidden') continue;
          const w = parsePx(cs[widthProp], 20);
          if (w <= 0) continue;
          const col = parseColor(cs[colorProp]);
          if (col.a === 0) continue;
          border[key] = w;
          borderColors[key] = col;
          if (!pickedColor) {
            borderColor = col;
            pickedColor = true;
          }
        }
        return { border, borderColor, borderColors };
      }

      function extractGradientFallbackColor(bgImage) {
        if (!bgImage || bgImage === 'none' || !bgImage.includes('gradient(')) {
          return null;
        }
        const m = bgImage.match(/(?:rgba?|hsla?|oklch|oklab|color)\([^)]+\)|#[0-9a-fA-F]{3,8}\b/i);
        if (!m) return null;
        const c = parseColor(m[0]);
        return c.a > 0 ? c : null;
      }

      function computeStyle(
        el,
        tag,
        cs,
        rect,
        parentRect,
        parentDisplay,
        display,
        gridCols,
        insideClosedDetails,
        opts = {}
      ) {
        const { border, borderColor, borderColors } = extractBorder(cs);
        let bgColor = parseColor(cs.backgroundColor);
        if (bgColor.a === 0) {
          const gradColor = extractGradientFallbackColor(cs.backgroundImage);
          if (gradColor) bgColor = gradColor;
        }
        const textColor = parseColor(cs.color);
        // If an element has bright/white text on a transparent background inside a card overlaid
        // on a photo/video (and NOT already inside a promoted CSS1 background-image card),
        // sample its real rendered backdrop pixel so white text never vanishes!
        const inPromotedBgCard = Boolean(el && el.closest && el.closest('[data-w2k-bgcard]'));
        if (
          bgColor.a === 0 &&
          !inPromotedBgCard &&
          el &&
          !insideClosedDetails &&
          textColor.a > 128 &&
          textColor.r + textColor.g + textColor.b > 620 &&
          rect.width >= 80 &&
          rect.height >= 24 &&
          rect.top >= 0 &&
          rect.top < 880
        ) {
          const sampled = sampleBackdropColor(rect);
          if (sampled && sampled.r + sampled.g + sampled.b < 600) {
            bgColor = sampled;
          }
        }
        const opacity = clampByte((parseFloat(cs.opacity) || 0) * 255);
        const fontSizePx = Math.max(8, Math.min(120, Math.round(parseFloat(cs.fontSize) || 16)));
        const fontWeight = parseFontWeight(cs.fontWeight);
        const fontItalic = cs.fontStyle === 'italic' || cs.fontStyle === 'oblique';
        const fontFamily = cs.fontFamily || 'sans-serif';
        const textAlign = mapTextAlign(cs.textAlign);
        const deco = (cs.textDecorationLine || cs.textDecoration || '').toLowerCase();
        const underline = deco.includes('underline');
        const uppercase = (cs.textTransform || '').toLowerCase() === 'uppercase';
        let lineHeightPct = null;
        if (cs.lineHeight && cs.lineHeight.endsWith('px')) {
          const lhPx = parseFloat(cs.lineHeight);
          if (Number.isFinite(lhPx) && lhPx > 0 && fontSizePx > 0) {
            lineHeightPct = Math.max(100, Math.min(220, Math.round((lhPx / fontSizePx) * 100)));
          }
        }
        const ws = (cs.whiteSpace || 'normal').toLowerCase();
        const preformatted = tag === 'pre' || ws === 'pre' || ws === 'pre-wrap' || ws === 'break-spaces';

        const justify = mapJustify(cs.justifyContent);
        const vAlign = opts.overrideVAlign || mapVAlign(tag, cs, display);
        const floatSide = parentDisplay === 'flexRow' || parentDisplay === 'grid' ? null : mapFloatSide(cs);
        const listStyleNone = (cs.listStyleType || '').toLowerCase() === 'none';

        const textLength = el ? (el.innerText || el.textContent || '').trim().length : 0;
        const clipsOverflow =
          (cs.overflow || '').toLowerCase() === 'hidden' ||
          (cs.overflowX || '').toLowerCase() === 'hidden' ||
          (cs.textOverflow || '').toLowerCase() === 'ellipsis';
        const nowrap =
          textLength > 0 &&
          textLength <= 34 &&
          !clipsOverflow &&
          (ws === 'nowrap' ||
            (!insideClosedDetails &&
              parentDisplay === 'flexRow' &&
              rect.height > 0 &&
              rect.height <= fontSizePx * 2.3));

        const isBlockLikeContainer =
          display === 'block' ||
          display === 'flexRow' ||
          display === 'flexCol' ||
          display === 'grid' ||
          display === 'table';

        const centered = Boolean(
          !insideClosedDetails &&
            floatSide === null &&
            isBlockLikeContainer &&
            parentDisplay !== 'flexRow' &&
            parentDisplay !== 'grid' &&
            parentRect &&
            rect.width >= 100 &&
            rect.width <= parentRect.width - 40 &&
            Math.abs((rect.left - parentRect.left) - (parentRect.right - rect.right)) <= 24
        );

        let gapPx = 0;
        if (typeof opts.overrideGapPx === 'number') {
          gapPx = opts.overrideGapPx;
        } else if (display === 'flexRow') {
          gapPx = parsePx(cs.columnGap, 100) || parsePx(cs.gap, 100);
        } else if (display === 'flexCol') {
          gapPx = parsePx(cs.rowGap, 100) || parsePx(cs.gap, 100);
        } else if (display === 'grid') {
          gapPx = parsePx(cs.columnGap, 100) || parsePx(cs.rowGap, 100) || parsePx(cs.gap, 100);
        }

        // Smart widthPx: only constrain when genuinely width-constrained
        let widthPx = null;
        if (typeof opts.forcedWidthPx === 'number' && opts.forcedWidthPx > 0) {
          widthPx = Math.max(1, Math.min(1000, Math.round(opts.forcedWidthPx)));
        } else if (!insideClosedDetails && rect.width > 0) {
          const roundedW = Math.max(1, Math.min(1000, Math.round(rect.width)));
          const parentW = parentRect && parentRect.width > 0 ? parentRect.width : viewportWidth;

          if (tag === 'img' || tag === 'input' || tag === 'textarea' || tag === 'select') {
            widthPx = roundedW;
          } else if (preformatted && roundedW >= 120 && roundedW < viewportWidth - 20) {
            widthPx = roundedW;
          } else if (display === 'inline') {
            widthPx = null;
          } else if (
            parentDisplay === 'flexRow' &&
            nowrap &&
            roundedW < 220 &&
            (tag === 'a' || tag === 'button' || tag === 'li' || tag === 'span')
          ) {
            // Let compact single-line nav/button items size to Year 2000 text width without wrapping
            widthPx = null;
          } else if (display === 'inlineBlock') {
            if (roundedW >= 240 && roundedW < parentW - 20) {
              widthPx = roundedW;
            }
          } else if (parentDisplay === 'flexRow' || parentDisplay === 'grid') {
            if (rect.width < parentW - 10 && roundedW <= Math.floor(viewportWidth * 0.82)) {
              widthPx = roundedW;
            }
          } else if (
            !INLINE_TEXT_TAGS.has(tag) &&
            tag !== 'ul' &&
            tag !== 'ol' &&
            tag !== 'li' &&
            display !== 'tableRow' &&
            display !== 'tableCell' &&
            rect.width < parentW - 20 &&
            rect.width < viewportWidth - 20
          ) {
            widthPx = roundedW;
          }
        }

        // Smart heightPx: NEVER set on elements with text or children (or shadow DOM);
        // ONLY on <img> and genuinely empty decorative spacer bars (height <= 40)
        let heightPx = null;
        if (!insideClosedDetails && rect.height > 0) {
          if (tag === 'img') {
            heightPx = Math.max(1, Math.min(1000, Math.round(rect.height)));
          } else if (
            el &&
            !VOID_TAGS.has(tag) &&
            !el.shadowRoot &&
            el.childNodes.length === 0 &&
            textLength === 0 &&
            (bgColor.a > 0 ||
              border.top > 0 ||
              border.bottom > 0 ||
              border.left > 0 ||
              border.right > 0) &&
            rect.height <= 40
          ) {
            heightPx = Math.max(1, Math.round(rect.height));
          }
        }

        let minHeightPx = null;
        if (!insideClosedDetails && heightPx === null && rect.height > 0) {
          const cssMinH = parsePx(cs.minHeight, 200);
          if (cssMinH > 0) {
            minHeightPx = cssMinH;
          } else if (
            display === 'flexRow' &&
            (tag === 'header' || tag === 'nav' || rect.height <= 120) &&
            rect.height >= 28 &&
            rect.height <= 120
          ) {
            minHeightPx = Math.round(rect.height);
          }
        }

        // Detect classic CSS aspect-ratio `padding-top` spacer hack (paddingTop >= 100px while
        // first visible child is positioned near the top of the box via `position: absolute; top: 0`)
        let padTop = parsePx(cs.paddingTop, 160);
        if (padTop >= 100 && el && !insideClosedDetails && rect.height > 0) {
          for (const ch of el.children) {
            const cr = ch.getBoundingClientRect();
            if (cr.width > 20 && cr.height > 20 && cr.top <= rect.top + 32) {
              padTop = 0;
              break;
            }
          }
        }

        return {
          display,
          gridCols: display === 'grid' ? gridCols : 0,
          boxSizing: cs.boxSizing === 'border-box' ? 'borderBox' : 'contentBox',
          widthPx,
          heightPx,
          minHeightPx,
          padding: {
            top: padTop,
            right: parsePx(cs.paddingRight, 160),
            bottom: parsePx(cs.paddingBottom, 160),
            left: parsePx(cs.paddingLeft, 160),
          },
          margin: {
            top: parsePx(cs.marginTop, 160),
            right: parsePx(cs.marginRight, 160),
            bottom: parsePx(cs.marginBottom, 160),
            left: parsePx(cs.marginLeft, 160),
          },
          border,
          borderColor,
          borderColors,
          bgColor,
          textColor,
          opacity,
          fontSizePx,
          fontWeight,
          fontItalic,
          fontFamily,
          textAlign,
          underline,
          uppercase,
          lineHeightPct,
          preformatted,
          gapPx,
          justify,
          vAlign,
          floatSide,
          centered,
          nowrap,
          listStyleNone,
        };
      }

      function makeSyntheticColumnWrapperStyle(widthPx, parentStyle) {
        return {
          display: 'block',
          gridCols: 0,
          boxSizing: 'borderBox',
          widthPx: Math.max(1, Math.min(1000, Math.round(widthPx))),
          heightPx: null,
          padding: { top: 0, right: 0, bottom: 0, left: 0 },
          margin: { top: 0, right: 0, bottom: 0, left: 0 },
          border: { top: 0, right: 0, bottom: 0, left: 0 },
          borderColor: { r: 0, g: 0, b: 0, a: 0 },
          bgColor: { r: 0, g: 0, b: 0, a: 0 },
          textColor: parentStyle ? parentStyle.textColor : { r: 0, g: 0, b: 0, a: 255 },
          opacity: 255,
          fontSizePx: parentStyle ? parentStyle.fontSizePx : 16,
          fontWeight: 400,
          fontItalic: false,
          fontFamily: parentStyle ? parentStyle.fontFamily : 'sans-serif',
          textAlign: 'left',
          underline: false,
          preformatted: false,
          gapPx: 0,
          justify: 'start',
          vAlign: 'top',
          floatSide: null,
          centered: false,
          nowrap: false,
          listStyleNone: false,
        };
      }

      function isInlineSibling(node) {
        if (!node) return false;
        if (node.nodeType === Node.TEXT_NODE) {
          return node.nodeValue && node.nodeValue.trim().length > 0;
        }
        if (node.nodeType === Node.ELEMENT_NODE) {
          const t = node.tagName.toLowerCase();
          if (SKIP_TAGS.has(t)) return false;
          if (INLINE_TEXT_TAGS.has(t) || t === 'img' || t === 'button' || t === 'input' || t === 'svg') {
            return true;
          }
          const d = getComputedStyle(node).display;
          return d === 'inline' || d === 'inline-block' || d === 'inline-flex';
        }
        return false;
      }

      function collectNodeText(nodes) {
        let out = '';
        for (const n of nodes) {
          if (!n) continue;
          if (n.kind === 'text') out += n.value;
          else if (Array.isArray(n.children)) out += collectNodeText(n.children);
        }
        return out;
      }

      // Map of interactive tab containers captured prior to full walk
      const tabContainerMap = new Map();

      function extractNode(
        node,
        parentRect,
        parentDisplay,
        parentPreformatted,
        depth,
        insideClosedDetails,
        forcedWidthPx = null,
        forceVisible = false
      ) {
        if (nodeCount >= MAX_NODES || depth > MAX_DEPTH) return [];

        if (node.nodeType === Node.TEXT_NODE) {
          const raw = node.nodeValue || '';
          if (!raw) return [];
          if (parentPreformatted) {
            nodeCount++;
            return [{ kind: 'text', value: raw }];
          }
          const collapsed = raw.replace(/[\r\n\t ]+/g, ' ');
          if (collapsed.trim().length === 0) {
            if (
              parentDisplay === 'inline' ||
              parentDisplay === 'inlineBlock' ||
              (isInlineSibling(node.previousSibling) && isInlineSibling(node.nextSibling))
            ) {
              nodeCount++;
              return [{ kind: 'text', value: ' ' }];
            }
            return [];
          }
          let val = collapsed;
          if (parentDisplay !== 'inline' && parentDisplay !== 'inlineBlock') {
            if (!isInlineSibling(node.previousSibling)) val = val.replace(/^ +/, '');
            if (!isInlineSibling(node.nextSibling)) val = val.replace(/ +$/, '');
          }
          if (!val) return [];
          nodeCount++;
          return [{ kind: 'text', value: val }];
        }

        if (node.nodeType !== Node.ELEMENT_NODE) return [];

        const el = node;
        const tag = el.tagName.toLowerCase();
        if (SKIP_TAGS.has(tag)) return [];
        if (tag === 'dialog' && !el.hasAttribute('open')) return [];

        const cs = getComputedStyle(el);
        if (!forceVisible && isHiddenByStyle(cs)) return [];

        // Skip background <img>/<video> already promoted into its card's CSS1 `background-image`!
        if (el.hasAttribute('data-w2k-bgmedia')) return [];

        // Check pre-captured interactive tab container
        if (tabContainerMap.has(el)) {
          const entry = tabContainerMap.get(el);
          const rect = el.getBoundingClientRect();
          const style = computeStyle(
            el,
            tag,
            cs,
            rect,
            parentRect,
            parentDisplay,
            'block',
            0,
            insideClosedDetails,
            { forcedWidthPx }
          );
          nodeCount++;
          return [
            {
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
              colspan: 1,
              isOpen: false,
              role: 'tabs',
              style,
              children: [...entry.tabNodes, ...entry.panelNodes, ...entry.otherChildren],
            },
          ];
        }

        // CSS background-image / mask-image icon box -> rasterized Year-2000 PNG <img>
        const cssIconRaster = cssIconAssetMap.get(el);
        if (cssIconRaster) {
          const rect = el.getBoundingClientRect();
          const ariaLabel = (el.getAttribute('aria-label') || el.getAttribute('title') || '').trim();
          const style = computeStyle(
            el,
            'img',
            cs,
            rect,
            parentRect,
            parentDisplay,
            'inlineBlock',
            0,
            insideClosedDetails,
            { forcedWidthPx: cssIconRaster.width }
          );
          style.widthPx = cssIconRaster.width;
          style.heightPx = cssIconRaster.height;
          style.bgColor = { r: 0, g: 0, b: 0, a: 0 };
          nodeCount++;
          return [
            {
              kind: 'element',
              tag: 'img',
              href: null,
              src: `__W2K_ASSET__:${cssIconRaster.assetKey}`,
              alt: ariaLabel,
              imgWidth: cssIconRaster.width,
              imgHeight: cssIconRaster.height,
              inputType: null,
              inputName: null,
              inputValue: null,
              placeholder: null,
              colspan: 1,
              isOpen: false,
              role: el.getAttribute('role') || null,
              style,
              children: [],
            },
          ];
        }

        // <video> -> rasterized Year-2000 poster/frame PNG <img>
        if (tag === 'video') {
          const rect = el.getBoundingClientRect();
          const rw = Math.round(rect.width);
          const rh = Math.round(rect.height);
          if (rw >= 20 && rh >= 20 && rw <= 1000 && rh <= 700) {
            const poster = el.getAttribute('poster') ? resolveUrl(el.getAttribute('poster')) : null;
            let srcVal = poster;
            if (!srcVal && el.readyState >= 2) {
              try {
                const vc = document.createElement('canvas');
                vc.width = rw;
                vc.height = rh;
                vc.getContext('2d').drawImage(el, 0, 0, rw, rh);
                const dataUrl = vc.toDataURL('image/png');
                if (dataUrl && dataUrl.startsWith('data:image/png;base64,')) {
                  const key = `img_${assetSeq++}`;
                  pngAssets[key] = { prefix: 'img', dataUrl };
                  srcVal = `__W2K_ASSET__:${key}`;
                }
              } catch {
                // cross-origin video
              }
            }
            if (srcVal) {
              const style = computeStyle(el, 'img', cs, rect, parentRect, parentDisplay, 'block', 0, insideClosedDetails, { forcedWidthPx: rw });
              style.widthPx = rw;
              style.heightPx = rh;
              nodeCount++;
              return [{
                kind: 'element',
                tag: 'img',
                href: null,
                src: srcVal,
                alt: el.getAttribute('aria-label') || '',
                imgWidth: rw,
                imgHeight: rh,
                inputType: null, inputName: null, inputValue: null, placeholder: null,
                inputChecked: false, formAction: null, formMethod: null,
                optionValue: null, optionSelected: false, buttonType: null,
                colspan: 1, isOpen: false, role: null, style, children: [],
              }];
            }
          }
          return [];
        }

        // Inline <svg> -> rasterized Year-2000 PNG <img>
        if (tag === 'svg') {
          const raster = svgAssetMap.get(el);
          if (raster) {
            const rect = el.getBoundingClientRect();
            const ariaLabel = (el.getAttribute('aria-label') || '').trim();
            const titleEl = el.querySelector('title');
            const titleText = titleEl ? (titleEl.textContent || '').trim() : '';
            const alt = ariaLabel || titleText || '';
            const imgDisplay = cs.display === 'block' ? 'block' : 'inlineBlock';
            const style = computeStyle(
              el,
              'img',
              cs,
              rect,
              parentRect,
              parentDisplay,
              imgDisplay,
              0,
              insideClosedDetails,
              { forcedWidthPx: raster.width }
            );
            style.widthPx = raster.width;
            style.heightPx = raster.height;
            nodeCount++;
            return [
              {
                kind: 'element',
                tag: 'img',
                href: null,
                src: `__W2K_ASSET__:${raster.assetKey}`,
                alt,
                imgWidth: raster.width,
                imgHeight: raster.height,
                inputType: null,
                inputName: null,
                inputValue: null,
                placeholder: null,
                colspan: 1,
                isOpen: false,
                role: el.getAttribute('role') || null,
                style,
                children: [],
              },
            ];
          }
          // Fallback if SVG wasn't rasterized (e.g. giant wave or tiny icon): skip decorative/aria-hidden
          return [];
        }

        // Unwrap <slot> elements in Shadow DOM
        if (tag === 'slot' && typeof el.assignedNodes === 'function') {
          const assigned = el.assignedNodes({ flatten: true });
          const nodesToWalk = assigned.length > 0 ? assigned : Array.from(el.childNodes);
          const out = [];
          for (const child of nodesToWalk) {
            if (nodeCount >= MAX_NODES) break;
            out.push(
              ...extractNode(
                child,
                parentRect,
                parentDisplay,
                parentPreformatted,
                depth + 1,
                insideClosedDetails,
                null,
                forceVisible
              )
            );
          }
          return out;
        }

        // Unwrap display: contents
        if (cs.display === 'contents') {
          const out = [];
          const sourceNodes = el.shadowRoot ? el.shadowRoot.childNodes : el.childNodes;
          for (const child of sourceNodes) {
            if (nodeCount >= MAX_NODES) break;
            out.push(
              ...extractNode(
                child,
                parentRect,
                parentDisplay,
                parentPreformatted,
                depth + 1,
                insideClosedDetails,
                null,
                forceVisible
              )
            );
          }
          return out;
        }

        const rect = el.getBoundingClientRect();
        const hasShadow = Boolean(el.shadowRoot);
        if (!insideClosedDetails && !forceVisible) {
          if (isVisuallyHidden(el, cs, rect)) return [];
          if (isDecorativeAbsoluteOrFixed(el, cs, rect)) return [];
          if (tag === 'img' && rect.width <= 1 && rect.height <= 1) return [];
          if (
            !VOID_TAGS.has(tag) &&
            !hasShadow &&
            rect.width === 0 &&
            rect.height === 0 &&
            el.childNodes.length === 0
          ) {
            return [];
          }
        }

        const layoutInfo = detectDisplayAndLayout(el, cs, insideClosedDetails || forceVisible);
        const { display, gridCols, plan } = layoutInfo;
        if (display === 'none' && !forceVisible) return [];
        const effDisplay = display === 'none' ? 'block' : display;

        const style = computeStyle(
          el,
          tag,
          cs,
          rect,
          parentRect,
          parentDisplay,
          effDisplay,
          gridCols,
          insideClosedDetails || forceVisible,
          {
            forcedWidthPx,
            overrideVAlign: layoutInfo.overrideVAlign,
            overrideGapPx: layoutInfo.overrideGapPx,
          }
        );

        // If this element was promoted to a CSS1 `background-image` card, attach its verified PNG asset
        // and preserve exact card width, height, and overlay text padding!
        const bgCardId = el.getAttribute('data-w2k-bgcard');
        if (bgCardId && bgCardAssets && bgCardAssets[bgCardId]) {
          const info = bgCardAssets[bgCardId];
          style.bgImage = info.url;
          style.widthPx = Math.max(1, Math.min(1000, info.w));
          style.minHeightPx = Math.max(1, Math.min(650, info.h));
          style.heightPx = style.minHeightPx;
          if (style.padding.top === 0 && style.padding.left === 0) {
            style.padding = { top: 14, right: 14, bottom: 14, left: 14 };
          }
        }

        let href = null;
        if (tag === 'a') {
          const rawHref = (el.getAttribute('href') || '').trim();
          if (rawHref && !/^javascript:/i.test(rawHref)) {
            if (proxyMode) {
              if (rawHref.startsWith('#')) {
                href = rawHref;
              } else {
                const abs = el.href || resolveUrl(rawHref);
                if (abs && /^https?:\/\//i.test(abs)) {
                  href = `/go?u=${encodeURIComponent(abs)}`;
                } else {
                  href = abs;
                }
              }
            } else {
              href = el.href || resolveUrl(rawHref);
            }
          } else if (proxyMode && (rawHref === '#' || /^javascript:/i.test(rawHref) || cs.cursor === 'pointer')) {
            const cid = `c${clickSeq++}`;
            el.setAttribute('data-w2k-cid', cid);
            href = `/click?cid=${cid}`;
          }
        }

        let src = null;
        let alt = null;
        let imgWidth = null;
        let imgHeight = null;
        if (tag === 'img') {
          const rasterImg = imgAssetMap.get(el);
          if (rasterImg) {
            src = `__W2K_ASSET__:${rasterImg.assetKey}`;
            imgWidth = rasterImg.width;
            imgHeight = rasterImg.height;
            style.widthPx = rasterImg.width;
            style.heightPx = rasterImg.height;
          } else {
            const rawSrc = el.currentSrc || el.src || el.getAttribute('src') || '';
            if (rawSrc.startsWith('data:image/svg+xml') && rawSrc.length > 4096) {
              return [];
            }
            src = resolveUrl(rawSrc) || (rawSrc.startsWith('data:') ? rawSrc : null);
            const rw = Math.round(rect.width || el.naturalWidth || 0);
            let rh = Math.round(rect.height || el.naturalHeight || 0);
            // If an image is a full-bleed position:absolute background behind overlay text, cap its
            // stacked height so the card stays compact in Year 2000 flow layout!
            if (cs.position === 'absolute' && rh > 280 && el.parentElement) {
              const pText = (el.parentElement.innerText || '').trim();
              if (pText.length > 5) {
                rh = Math.min(rh, 260);
              }
            }
            imgWidth = rw > 0 ? Math.min(1000, rw) : null;
            imgHeight = rh > 0 ? Math.min(1000, rh) : null;
            if (imgHeight !== null) style.heightPx = imgHeight;
          }
          alt = el.hasAttribute('alt') ? el.getAttribute('alt') : null;
        }

        let inputType = null;
        let inputName = null;
        let inputValue = null;
        let placeholder = null;
        let inputChecked = false;
        let formAction = null;
        let formMethod = null;
        let optionValue = null;
        let optionSelected = false;
        let buttonType = null;

        if (tag === 'form') {
          if (proxyMode) {
            const fid = `f${formSeq++}`;
            el.setAttribute('data-w2k-fid', fid);
            formAction = `/form?fid=${fid}`;
            formMethod = 'post';
          } else {
            const rawAct = (el.getAttribute('action') || '').trim();
            formAction = rawAct ? (resolveUrl(rawAct) || rawAct) : window.location.href;
            formMethod = (el.getAttribute('method') || 'get').toLowerCase();
          }
        } else if (tag === 'input' || tag === 'textarea' || tag === 'select') {
          inputType = el.getAttribute('type') || (tag === 'input' ? 'text' : null);
          inputName = el.getAttribute('name') || null;
          if (proxyMode && !inputName && el.closest && el.closest('form')) {
            inputName = `w2k_f_${fieldSeq++}`;
            el.setAttribute('data-w2k-fname', inputName);
          }
          if (tag === 'input') {
            inputChecked = Boolean(el.checked);
            const tLow = (inputType || 'text').toLowerCase();
            if (tLow === 'submit' || tLow === 'reset' || tLow === 'button') {
              const v = el.value || el.getAttribute('value') || el.getAttribute('aria-label') || (tLow === 'submit' ? 'Go' : '');
              inputValue = v ? String(v) : null;
            } else {
              const v = typeof el.value === 'string' ? el.value : (el.getAttribute('value') || '');
              inputValue = v.length > 0 ? String(v) : null;
            }
          }
          placeholder = el.getAttribute('placeholder') || el.getAttribute('aria-label') || null;
        } else if (tag === 'option') {
          optionValue = el.value !== undefined && el.value !== null ? String(el.value) : null;
          optionSelected = Boolean(el.selected);
        } else if (tag === 'button') {
          const inForm = Boolean(el.closest && el.closest('form'));
          const rawBt = (el.getAttribute('type') || (inForm ? 'submit' : 'button')).toLowerCase();
          buttonType = rawBt;
          inputName = el.getAttribute('name') || null;
          if (proxyMode && !(inForm && (rawBt === 'submit' || rawBt === 'reset'))) {
            const cid = `c${clickSeq++}`;
            el.setAttribute('data-w2k-cid', cid);
            href = `/click?cid=${cid}`;
          }
        } else if (
          proxyMode &&
          !href &&
          (el.getAttribute('role') === 'button' || el.hasAttribute('onclick')) &&
          !el.closest('a') &&
          !el.closest('button')
        ) {
          const cid = `c${clickSeq++}`;
          el.setAttribute('data-w2k-cid', cid);
          href = `/click?cid=${cid}`;
        }

        const colspan = tag === 'td' || tag === 'th' ? Math.max(1, el.colSpan || 1) : 1;
        const isOpen = tag === 'details' ? Boolean(el.open) : false;
        const role = el.getAttribute('role') || null;

        nodeCount++;

        const children = [];
        if (!VOID_TAGS.has(tag)) {
          const effectiveRect = rect.width > 0 ? rect : parentRect;

          if (plan && plan.kind === 'columns') {
            // Reconstruct asymmetric multi-column sidebar + stacked content layout
            for (const col of plan.columns) {
              if (nodeCount >= MAX_NODES) break;
              const colW = Math.max(1, Math.min(1000, Math.round(col.maxRight - col.minLeft)));
              if (col.items.length === 1) {
                const item = col.items[0];
                const extracted = extractNode(
                  item.el,
                  effectiveRect,
                  effDisplay,
                  style.preformatted,
                  depth + 1,
                  insideClosedDetails,
                  colW,
                  forceVisible
                );
                for (const c of extracted) children.push(c);
              } else {
                const colRect = {
                  left: col.minLeft,
                  right: col.maxRight,
                  top: col.minTop,
                  bottom: col.maxBottom,
                  width: colW,
                  height: Math.max(1, col.maxBottom - col.minTop),
                };
                const colKids = [];
                for (const item of col.items) {
                  if (nodeCount >= MAX_NODES) break;
                  const extracted = extractNode(
                    item.el,
                    colRect,
                    'block',
                    style.preformatted,
                    depth + 2,
                    insideClosedDetails,
                    null,
                    forceVisible
                  );
                  for (const c of extracted) colKids.push(c);
                }
                if (colKids.length > 0) {
                  nodeCount++;
                  children.push({
                    kind: 'element',
                    tag: 'div',
                    href: null,
                    src: null,
                    alt: null,
                    imgWidth: null,
                    imgHeight: null,
                    inputType: null,
                    inputName: null,
                    inputValue: null,
                    placeholder: null,
                    colspan: 1,
                    isOpen: false,
                    role: null,
                    style: makeSyntheticColumnWrapperStyle(colW, style),
                    children: colKids,
                  });
                }
              }
            }
          } else if (plan && plan.kind === 'visualRows') {
            for (const vr of plan.rows) {
              if (nodeCount >= MAX_NODES) break;
              const sumW = vr.items.reduce((acc, c) => acc + c.rect.width, 0);
              if (vr.items.length >= 2 && vr.items.length <= 6 && sumW <= viewportWidth + 40) {
                const rowKids = [];
                for (const item of vr.items) {
                  if (nodeCount >= MAX_NODES) break;
                  const extracted = extractNode(
                    item.el,
                    effectiveRect,
                    'flexRow',
                    style.preformatted,
                    depth + 2,
                    insideClosedDetails,
                    Math.round(item.rect.width),
                    forceVisible
                  );
                  for (const c of extracted) rowKids.push(c);
                }
                if (rowKids.length > 0) {
                  nodeCount++;
                  const rStyle = makeSyntheticColumnWrapperStyle(Math.min(1000, Math.round(effectiveRect.width || viewportWidth)), style);
                  rStyle.display = 'flexRow';
                  rStyle.widthPx = null;
                  rStyle.gapPx = plan.gapPx || 12;
                  rStyle.margin = { top: 0, right: 0, bottom: 12, left: 0 };
                  children.push({
                    kind: 'element',
                    tag: 'div',
                    href: null, src: null, alt: null, imgWidth: null, imgHeight: null,
                    inputType: null, inputName: null, inputValue: null, placeholder: null,
                    inputChecked: false, formAction: null, formMethod: null,
                    optionValue: null, optionSelected: false, buttonType: null,
                    colspan: 1, isOpen: false, role: null,
                    style: rStyle,
                    children: rowKids,
                  });
                }
              } else {
                for (const item of vr.items) {
                  if (nodeCount >= MAX_NODES) break;
                  const extracted = extractNode(
                    item.el,
                    effectiveRect,
                    'block',
                    style.preformatted,
                    depth + 1,
                    insideClosedDetails,
                    null,
                    forceVisible
                  );
                  for (const c of extracted) children.push(c);
                }
              }
            }
          } else if (plan && plan.kind === 'sorted') {
            for (const item of plan.items) {
              if (nodeCount >= MAX_NODES) break;
              const visItemW = Math.min(
                Math.round(item.rect.width),
                Math.max(1, viewportWidth - Math.max(0, Math.round(item.rect.left)))
              );
              const colW = plan.enforceColWidths ? visItemW : null;
              const extracted = extractNode(
                item.el,
                effectiveRect,
                effDisplay,
                style.preformatted,
                depth + 1,
                insideClosedDetails,
                colW,
                forceVisible
              );
              for (const c of extracted) children.push(c);
            }
          } else {
            let seenSummary = false;
            const sourceNodes = el.shadowRoot ? el.shadowRoot.childNodes : el.childNodes;
            for (const child of sourceNodes) {
              if (nodeCount >= MAX_NODES) break;
              let childClosed = insideClosedDetails;
              if (tag === 'details' && !isOpen) {
                const isSummary =
                  !seenSummary &&
                  child.nodeType === Node.ELEMENT_NODE &&
                  child.tagName.toLowerCase() === 'summary';
                if (isSummary) {
                  seenSummary = true;
                  childClosed = insideClosedDetails;
                } else {
                  childClosed = true;
                }
              }
              const extracted = extractNode(
                child,
                effectiveRect,
                effDisplay,
                style.preformatted,
                depth + 1,
                childClosed,
                null,
                forceVisible
              );
              for (const c of extracted) children.push(c);
            }
          }
        }

        // In proxyMode, if a <form> has a visible text/textarea input but the modern site hid its
        // submit button via JS until typing (e.g. DuckDuckGo), append a clean HTML 4.01 Submit button!
        if (proxyMode && tag === 'form') {
          let hasTextField = false;
          let hasSubmit = false;
          const scanForm = (ns) => {
            for (const n of ns) {
              if (!n || n.kind !== 'element') continue;
              if (n.tag === 'textarea' || (n.tag === 'input' && (!n.inputType || /^(text|search|email|url|password)$/i.test(n.inputType)))) {
                hasTextField = true;
              }
              if ((n.tag === 'input' && /^submit$/i.test(n.inputType || '')) || (n.tag === 'button' && (!n.buttonType || n.buttonType === 'submit'))) {
                hasSubmit = true;
              }
              if (Array.isArray(n.children)) scanForm(n.children);
            }
          };
          scanForm(children);
          if (hasTextField && !hasSubmit) {
            children.push({
              kind: 'element',
              tag: 'input',
              href: null,
              src: null,
              alt: null,
              imgWidth: null,
              imgHeight: null,
              inputType: 'submit',
              inputName: null,
              inputValue: 'Search',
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
              style: {
                display: 'inlineBlock',
                gridCols: 0,
                boxSizing: 'borderBox',
                widthPx: null,
                heightPx: null,
                padding: { top: 4, right: 12, bottom: 4, left: 12 },
                margin: { top: 4, right: 0, bottom: 4, left: 6 },
                border: { top: 1, right: 1, bottom: 1, left: 1 },
                borderColor: { r: 100, g: 100, b: 100, a: 255 },
                bgColor: { r: 236, g: 233, b: 216, a: 255 },
                textColor: { r: 0, g: 0, b: 0, a: 255 },
                opacity: 255,
                fontSizePx: 12,
                fontWeight: 700,
                fontItalic: false,
                fontFamily: 'Verdana, Arial, sans-serif',
                textAlign: 'center',
                underline: false,
                preformatted: false,
                gapPx: 0,
                justify: 'start',
                vAlign: 'middle',
                floatSide: null,
                centered: false,
                nowrap: true,
                listStyleNone: false,
              },
              children: [],
            });
          }
        }

        // Enforce strict heightPx invariant: NEVER keep heightPx if element ended up with children
        // (except promoted CSS1 `background-image` cards whose height preserves the full photo backdrop!)
        if (tag !== 'img' && !style.bgImage && children.length > 0) {
          style.heightPx = null;
        }

        const isSelfContent =
          VOID_TAGS.has(tag) ||
          tag === 'textarea' ||
          tag === 'select' ||
          tag === 'button' ||
          tag === 'td' ||
          tag === 'th' ||
          tag === 'details';
        if (
          !isSelfContent &&
          children.length === 0 &&
          style.bgColor.a === 0 &&
          style.border.top === 0 &&
          style.border.bottom === 0 &&
          style.border.left === 0 &&
          style.border.right === 0 &&
          style.heightPx === null
        ) {
          nodeCount--;
          return [];
        }

        return [
          {
            kind: 'element',
            tag,
            href,
            src,
            alt,
            imgWidth,
            imgHeight,
            inputType,
            inputName,
            inputValue,
            placeholder,
            inputChecked,
            formAction,
            formMethod,
            optionValue,
            optionSelected,
            buttonType,
            colspan,
            isOpen,
            role,
            style,
            children,
          },
        ];
      }

      // --- Phase B: Interactive Tab Widget Capture (role="tabs") ---
      async function captureTabWidgets() {
        const tablists = Array.from(document.querySelectorAll('[role="tablist"]'));
        for (const tablist of tablists) {
          const tlCs = getComputedStyle(tablist);
          if (isHiddenByStyle(tlCs)) continue;

          const tabs = Array.from(tablist.querySelectorAll('[role="tab"]')).filter((t) => {
            const tcs = getComputedStyle(t);
            const tr = t.getBoundingClientRect();
            return !isHiddenByStyle(tcs) && tr.width > 0 && tr.height > 0;
          });
          if (tabs.length < 2 || tabs.length > 6) continue;

          const container = tablist.parentElement;
          if (!container || container === document.body || container === document.documentElement) {
            continue;
          }
          // Skip if container or ancestor already registered
          let alreadyHandled = false;
          for (const existing of tabContainerMap.keys()) {
            if (existing === container || existing.contains(container) || container.contains(existing)) {
              alreadyHandled = true;
              break;
            }
          }
          if (alreadyHandled) continue;

          const containerRect = container.getBoundingClientRect();
          const containerCs = getComputedStyle(container);
          const containerStyle = computeStyle(
            container,
            container.tagName.toLowerCase(),
            containerCs,
            containerRect,
            container.parentElement ? container.parentElement.getBoundingClientRect() : containerRect,
            'block',
            'block',
            0,
            false
          );

          // Build role="tab" label nodes
          const tabNodes = [];
          for (const tabEl of tabs) {
            const tcs = getComputedStyle(tabEl);
            const trect = tabEl.getBoundingClientRect();
            const tStyle = computeStyle(
              tabEl,
              tabEl.tagName.toLowerCase(),
              tcs,
              trect,
              tablist.getBoundingClientRect(),
              'flexRow',
              'inlineBlock',
              0,
              false
            );
            tStyle.nowrap = true;
            tStyle.widthPx = null;
            tStyle.heightPx = null;
            const labelText = (tabEl.innerText || tabEl.textContent || '').trim();
            tabNodes.push({
              kind: 'element',
              tag: 'div',
              href: null,
              src: null,
              alt: null,
              imgWidth: null,
              imgHeight: null,
              inputType: null,
              inputName: null,
              inputValue: null,
              placeholder: null,
              colspan: 1,
              isOpen: false,
              role: 'tab',
              style: tStyle,
              children: [{ kind: 'text', value: labelText }],
            });
          }

          // Case 1: Static [role="tabpanel"] children already present in container
          const staticPanels = Array.from(container.querySelectorAll('[role="tabpanel"]')).filter(
            (p) => !tablist.contains(p)
          );
          if (staticPanels.length >= tabs.length) {
            const panelNodes = [];
            for (let i = 0; i < tabs.length; i++) {
              const pEl = staticPanels[i];
              const savedCount = nodeCount;
              const extracted = extractNode(pEl, containerRect, 'block', false, 1, false, null, true);
              nodeCount = savedCount;
              const pStyle = makeSyntheticColumnWrapperStyle(containerRect.width || 600, containerStyle);
              pStyle.widthPx = null;
              panelNodes.push({
                kind: 'element',
                tag: 'div',
                href: null,
                src: null,
                alt: null,
                imgWidth: null,
                imgHeight: null,
                inputType: null,
                inputName: null,
                inputValue: null,
                placeholder: null,
                colspan: 1,
                isOpen: false,
                role: 'tabpanel',
                style: pStyle,
                children: extracted,
              });
            }
            const otherChildren = [];
            for (const ch of Array.from(container.children)) {
              if (ch === tablist || ch.contains(tablist)) continue;
              if (staticPanels.includes(ch) || staticPanels.some((p) => ch.contains(p))) continue;
              const savedCount = nodeCount;
              const ext = extractNode(ch, containerRect, 'block', false, 1, false);
              nodeCount = savedCount;
              for (const x of ext) otherChildren.push(x);
            }
            tabContainerMap.set(container, { tabNodes, panelNodes, otherChildren });
            continue;
          }

          // Case 2: Dynamic JS/React/Vue tab container (e.g. lean-lang.org hero code tabs)
          const getContentSiblings = () =>
            Array.from(container.children).filter((ch) => ch !== tablist && !ch.contains(tablist));
          if (getContentSiblings().length === 0) continue;

          let initIdx = tabs.findIndex((t) => t.getAttribute('aria-selected') === 'true');
          if (initIdx < 0) initIdx = 0;

          const panelNodes = [];
          const panelTextSignatures = new Set();

          for (let i = 0; i < tabs.length; i++) {
            try {
              tabs[i].click();
              await new Promise((r) => setTimeout(r, 150));
              await rasterizeMediaInSubtree(container);
            } catch {
              // ignore click errors
            }
            const panelKids = [];
            const savedCount = nodeCount;
            for (const sib of getContentSiblings()) {
              const ext = extractNode(sib, containerRect, 'block', false, 1, false);
              for (const x of ext) panelKids.push(x);
            }
            nodeCount = savedCount;

            const sig = collectNodeText(panelKids).replace(/\s+/g, ' ').trim().slice(0, 400);
            panelTextSignatures.add(sig);

            const pStyle = makeSyntheticColumnWrapperStyle(containerRect.width || 600, containerStyle);
            pStyle.widthPx = null;
            panelNodes.push({
              kind: 'element',
              tag: 'div',
              href: null,
              src: null,
              alt: null,
              imgWidth: null,
              imgHeight: null,
              inputType: null,
              inputName: null,
              inputValue: null,
              placeholder: null,
              colspan: 1,
              isOpen: false,
              role: 'tabpanel',
              style: pStyle,
              children: panelKids,
            });
          }

          // Restore originally active tab
          try {
            tabs[initIdx].click();
            await new Promise((r) => setTimeout(r, 120));
          } catch {
            // ignore restore errors
          }

          if (panelTextSignatures.size >= 2 && panelNodes.length === tabs.length) {
            tabContainerMap.set(container, { tabNodes, panelNodes, otherChildren: [] });
          }
        }
      }

      if (captureTabs) {
        await captureTabWidgets();
      }

      // Resolve bodyBg
      let bodyBg = parseColor(getComputedStyle(document.body).backgroundColor);
      if (bodyBg.a === 0) {
        bodyBg = parseColor(getComputedStyle(document.documentElement).backgroundColor);
      }
      if (bodyBg.a === 0) {
        bodyBg = { r: 255, g: 255, b: 255, a: 255 };
      }

      const bodyRect = document.body.getBoundingClientRect();
      const rootRect = {
        width: bodyRect.width > 0 ? bodyRect.width : viewportWidth,
        height: bodyRect.height > 0 ? bodyRect.height : 900,
        top: 0,
        left: 0,
        right: viewportWidth,
        bottom: 900,
      };

      const bodyNodes = [];
      for (const child of document.body.childNodes) {
        if (nodeCount >= MAX_NODES) break;
        const extracted = extractNode(child, rootRect, 'block', false, 0, false);
        for (const n of extracted) bodyNodes.push(n);
      }

      const bodyCs = getComputedStyle(document.body);
      const bodyMargin = {
        top: parsePx(bodyCs.marginTop, 80),
        right: parsePx(bodyCs.marginRight, 80),
        bottom: parsePx(bodyCs.marginBottom, 80),
        left: parsePx(bodyCs.marginLeft, 80),
      };
      const bodyPadding = {
        top: parsePx(bodyCs.paddingTop, 80),
        right: parsePx(bodyCs.paddingRight, 80),
        bottom: parsePx(bodyCs.paddingBottom, 80),
        left: parsePx(bodyCs.paddingLeft, 80),
      };

      return {
        computedDom: {
          title: document.title || '',
          url: window.location.href,
          viewportWidth,
          bodyBg,
          bodyMargin,
          bodyPadding,
          body: bodyNodes,
        },
        pngAssets,
      };
    },
    { viewportWidth, proxyMode, captureTabs, backdropPngB64, bgCardAssets }
  );

  if (targetAssetsDir) {
    const keyToRelPath = writeAssetFiles(pngAssets, targetAssetsDir, assetUrlPrefix);
    rewriteAssetSrcs(computedDom.body, keyToRelPath);
  }
  return computedDom;
}

async function runCli() {
  const args = process.argv.slice(2);
  if (args.length < 3) usage();
  const [targetUrl, outJsonPath, beforePngPath] = args;
  const absOutJson = path.resolve(outJsonPath);
  const absBeforePng = path.resolve(beforePngPath);
  const outDir = path.dirname(absOutJson);
  const assetsDir = path.join(outDir, 'assets');
  fs.mkdirSync(outDir, { recursive: true });
  fs.mkdirSync(assetsDir, { recursive: true });
  fs.mkdirSync(path.dirname(absBeforePng), { recursive: true });

  const browser = await chromium.launch({
    executablePath: CHROME_PATH,
    headless: true,
    args: ['--no-sandbox', '--disable-setuid-sandbox', '--disable-dev-shm-usage', '--disable-blink-features=AutomationControlled'],
  });

  try {
    const context = await browser.newContext({
      viewport: VIEWPORT,
      deviceScaleFactor: 1,
      userAgent: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36',
    });
    const page = await context.newPage();

    await page.goto(targetUrl, { waitUntil: 'domcontentloaded', timeout: 45000 });
    await page.waitForLoadState('networkidle', { timeout: 5000 }).catch(() => {});
    await page.waitForTimeout(1500);

    await dismissCookieBanners(page);

    await page.evaluate(async () => {
      try {
        if (document.fonts && document.fonts.ready) {
          await Promise.race([
            document.fonts.ready,
            new Promise((resolve) => setTimeout(resolve, 1500)),
          ]);
        }
      } catch {
        // ignore font wait errors
      }
    });
    await page.waitForTimeout(500);

    await page.screenshot({ path: absBeforePng, fullPage: false });

    const computedDom = await extractPageDom(page, {
      assetsDir,
      assetUrlPrefix: 'assets/',
      proxyMode: false,
      viewportWidth: VIEWPORT.width,
      captureTabs: true,
    });

    fs.writeFileSync(absOutJson, JSON.stringify(computedDom), 'utf8');
  } finally {
    await browser.close();
  }
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  runCli().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
