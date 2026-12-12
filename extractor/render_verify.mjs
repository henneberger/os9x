#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { chromium } from 'playwright-core';

const CHROME_PATH = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const VIEWPORT = { width: 1024, height: 900 };

function usage() {
  console.error('Usage: node render_verify.mjs <htmlFilePath> <afterPngPath> [beforePngPath]');
  process.exit(1);
}

const args = process.argv.slice(2);
if (args.length < 2) usage();

const [htmlFilePath, afterPngPath, beforePngPath] = args;
const absHtmlPath = path.resolve(htmlFilePath);
const absPngPath = path.resolve(afterPngPath);
const absBeforePngPath = beforePngPath ? path.resolve(beforePngPath) : null;

if (!fs.existsSync(absHtmlPath)) {
  console.error(`HTML file not found: ${absHtmlPath}`);
  process.exit(1);
}

fs.mkdirSync(path.dirname(absPngPath), { recursive: true });

const rawBytes = fs.readFileSync(absHtmlPath);
const fileSizeBytes = rawBytes.length;
let nonAsciiBytes = 0;
for (let i = 0; i < rawBytes.length; i++) {
  if (rawBytes[i] >= 128) nonAsciiBytes++;
}

async function computeLayoutSimilarity(context, beforePath, afterPath) {
  if (!beforePath || !fs.existsSync(beforePath) || !fs.existsSync(afterPath)) {
    return null;
  }
  const beforeB64 = fs.readFileSync(beforePath).toString('base64');
  const afterB64 = fs.readFileSync(afterPath).toString('base64');
  const simPage = await context.newPage();
  try {
    const pct = await simPage.evaluate(
      async ({ bUrl, aUrl }) => {
        function loadImg(url) {
          return new Promise((resolve, reject) => {
            const img = new Image();
            img.onload = () => resolve(img);
            img.onerror = reject;
            img.src = url;
          });
        }
        const [imgB, imgA] = await Promise.all([loadImg(bUrl), loadImg(aUrl)]);
        const W = 64;
        const H = 64;
        const cB = document.createElement('canvas');
        const cA = document.createElement('canvas');
        cB.width = W;
        cB.height = H;
        cA.width = W;
        cA.height = H;
        const ctxB = cB.getContext('2d');
        const ctxA = cA.getContext('2d');
        ctxB.drawImage(imgB, 0, 0, W, H);
        ctxA.drawImage(imgA, 0, 0, W, H);
        const dB = ctxB.getImageData(0, 0, W, H).data;
        const dA = ctxA.getImageData(0, 0, W, H).data;

        const n = W * H;
        let sumAbsRgb = 0;
        const lumB = new Float64Array(n);
        const lumA = new Float64Array(n);
        let meanB = 0;
        let meanA = 0;

        for (let i = 0; i < n; i++) {
          const o = i * 4;
          const rB = dB[o], gB = dB[o + 1], bB = dB[o + 2];
          const rA = dA[o], gA = dA[o + 1], bA = dA[o + 2];
          sumAbsRgb += (Math.abs(rB - rA) + Math.abs(gB - gA) + Math.abs(bB - bA)) / 3;
          const lB = 0.299 * rB + 0.587 * gB + 0.114 * bB;
          const lA = 0.299 * rA + 0.587 * gA + 0.114 * bA;
          lumB[i] = lB;
          lumA[i] = lA;
          meanB += lB;
          meanA += lA;
        }
        meanB /= n;
        meanA /= n;

        let cov = 0;
        let varB = 0;
        let varA = 0;
        for (let i = 0; i < n; i++) {
          const db = lumB[i] - meanB;
          const da = lumA[i] - meanA;
          cov += db * da;
          varB += db * db;
          varA += da * da;
        }

        const rgbSim = Math.max(0, 1 - sumAbsRgb / (n * 255));
        let lumCorr = 0;
        if (varB > 1e-6 && varA > 1e-6) {
          lumCorr = Math.max(0, cov / Math.sqrt(varB * varA));
        } else if (varB <= 1e-6 && varA <= 1e-6) {
          lumCorr = rgbSim;
        }

        const combined = (0.5 * rgbSim + 0.5 * lumCorr) * 100;
        return Math.round(combined * 10) / 10;
      },
      {
        bUrl: `data:image/png;base64,${beforeB64}`,
        aUrl: `data:image/png;base64,${afterB64}`,
      }
    );
    return pct;
  } catch {
    return null;
  } finally {
    await simPage.close();
  }
}

async function run() {
  const browser = await chromium.launch({
    executablePath: CHROME_PATH,
    headless: true,
    args: ['--no-sandbox', '--disable-setuid-sandbox', '--disable-dev-shm-usage'],
  });

  const consoleErrors = [];

  try {
    const context = await browser.newContext({
      viewport: VIEWPORT,
      deviceScaleFactor: 1,
    });
    const page = await context.newPage();

    page.on('console', (msg) => {
      if (msg.type() === 'error') {
        consoleErrors.push(msg.text());
      }
    });
    page.on('pageerror', (err) => {
      consoleErrors.push(err.message || String(err));
    });

    const fileUrl = pathToFileURL(absHtmlPath).href;
    await page.goto(fileUrl, { waitUntil: 'load', timeout: 30000 });
    await page.waitForLoadState('networkidle', { timeout: 4000 }).catch(() => {});
    await page.waitForTimeout(500);

    await page.screenshot({ path: absPngPath, fullPage: false });

    const audit = await page.evaluate(async () => {
      const html5Tags = [
        'section', 'article', 'nav', 'header', 'footer', 'main', 'aside',
        'details', 'summary', 'video', 'audio', 'canvas', 'svg',
        'figure', 'figcaption', 'mark', 'time'
      ];
      const html5TagsFound = [];
      for (const tag of html5Tags) {
        if (document.querySelector(tag)) {
          html5TagsFound.push(tag);
        }
      }

      const svgTagsFound = document.querySelectorAll('svg').length;

      const cssTexts = [];
      for (const st of document.querySelectorAll('style')) {
        cssTexts.push(st.textContent || '');
      }
      for (const el of document.querySelectorAll('[style]')) {
        cssTexts.push(el.getAttribute('style') || '');
      }
      const allCss = cssTexts.join('\n');

      const forbiddenCssChecks = [
        { name: 'flex', re: /\bflex\b/i },
        { name: 'grid', re: /\bgrid\b/i },
        { name: 'border-radius', re: /border-radius/i },
        { name: 'box-shadow', re: /box-shadow/i },
        { name: 'rgba', re: /\brgba\s*\(/i },
        { name: 'opacity', re: /\bopacity\b/i },
        { name: 'expression', re: /\bexpression\s*\(/i },
        { name: 'var(', re: /\bvar\s*\(/i },
      ];
      const modernCssFound = [];
      for (const { name, re } of forbiddenCssChecks) {
        if (re.test(allCss)) {
          modernCssFound.push(name);
        }
      }

      // 1. Test Micro-JS disclosure toggles (a.w2k_trig -> w2kToggle)
      const disclosureSelector =
        'a.w2k_trig, [onclick*="w2kToggle" i], [data-w2k-toggle], [data-w2k-target], .w2k-toggle, .w2k-trigger';
      const disclosureTriggers = Array.from(document.querySelectorAll(disclosureSelector));
      const disclosureWidgetsFound = disclosureTriggers.length;
      let toggleTested = false;
      let toggleWorked = false;

      if (disclosureTriggers.length > 0) {
        const trigger = disclosureTriggers[0];

        function resolveTarget(el) {
          const explicitId =
            el.getAttribute('data-w2k-target') ||
            el.getAttribute('data-w2k') ||
            el.getAttribute('aria-controls');
          if (explicitId) {
            const byId = document.getElementById(explicitId.replace(/^#/, ''));
            if (byId) return byId;
          }
          const handlerText = (el.getAttribute('onclick') || '') + ' ' + (el.getAttribute('href') || '');
          const m = handlerText.match(/['"]([A-Za-z0-9_-]+)['"]/);
          if (m) {
            const byId = document.getElementById(m[1]);
            if (byId) return byId;
          }
          return null;
        }

        const idEls = Array.from(document.querySelectorAll('[id]'));
        const beforeDisplays = new Map();
        for (const el of idEls) {
          beforeDisplays.set(el, getComputedStyle(el).display);
        }

        let target = resolveTarget(trigger);
        const beforeTargetDisplay = target ? getComputedStyle(target).display : null;

        toggleTested = true;
        trigger.click();
        await new Promise((r) => setTimeout(r, 30));

        if (!target) {
          for (const el of idEls) {
            if (getComputedStyle(el).display !== beforeDisplays.get(el)) {
              target = el;
              break;
            }
          }
        }

        if (target) {
          const initial = beforeTargetDisplay !== null ? beforeTargetDisplay : beforeDisplays.get(target);
          const afterFirst = getComputedStyle(target).display;
          trigger.click();
          await new Promise((r) => setTimeout(r, 30));
          const afterSecond = getComputedStyle(target).display;
          toggleWorked = afterFirst !== initial && afterSecond === initial;
        }
      }

      // 2. Test Micro-JS tab widgets (a.w2k_tab -> w2kTab)
      const tabTriggers = Array.from(document.querySelectorAll('a.w2k_tab, [onclick*="w2kTab" i]'));
      const tabGroups = new Map();
      for (const tabEl of tabTriggers) {
        const handler = (tabEl.getAttribute('onclick') || '') + ' ' + (tabEl.getAttribute('href') || '');
        const m = handler.match(/w2kTab\s*\(\s*['"]([^'"]+)['"]\s*,\s*(\d+)\s*,\s*(\d+)\s*\)/);
        if (m) {
          const baseId = m[1];
          const idx = parseInt(m[3], 10);
          if (!tabGroups.has(baseId)) tabGroups.set(baseId, []);
          tabGroups.get(baseId).push({ el: tabEl, idx });
        }
      }

      let tabTested = false;
      let tabWorked = false;
      const tabGroupsFound = tabGroups.size;

      for (const [baseId, entries] of tabGroups.entries()) {
        entries.sort((a, b) => a.idx - b.idx);
        if (entries.length < 2) continue;
        const tab0 = entries[0].el;
        const tab1 = entries[1].el;
        const panel0 = document.getElementById(`${baseId}_0`);
        const panel1 = document.getElementById(`${baseId}_1`);
        if (!panel0 || !panel1) continue;

        tabTested = true;
        tab1.click();
        await new Promise((r) => setTimeout(r, 30));
        const p0HiddenAfterTab2 = getComputedStyle(panel0).display === 'none';
        const p1ShownAfterTab2 = getComputedStyle(panel1).display !== 'none';

        tab0.click();
        await new Promise((r) => setTimeout(r, 30));
        const p0ShownAfterTab1 = getComputedStyle(panel0).display !== 'none';
        const p1HiddenAfterTab1 = getComputedStyle(panel1).display === 'none';

        tabWorked = p0HiddenAfterTab2 && p1ShownAfterTab2 && p0ShownAfterTab1 && p1HiddenAfterTab1;
        break;
      }

      const widgetsFound = disclosureWidgetsFound + tabGroupsFound;
      const horizontalOverflowPx = Math.max(0, document.documentElement.scrollWidth - 1024);

      const imgs = Array.from(document.querySelectorAll('img'));
      let brokenImages = 0;
      for (const img of imgs) {
        if (!img.complete || img.naturalWidth === 0) {
          brokenImages++;
        }
      }

      const textLength = (document.body ? document.body.innerText || '' : '').trim().length;
      const linkCount = document.querySelectorAll('a[href]').length;
      const tableCount = document.querySelectorAll('table').length;
      const imageCount = imgs.length;

      return {
        html5TagsFound,
        svgTagsFound,
        modernCssFound,
        inlineJsErrors: {
          widgetsFound,
          disclosureWidgetsFound,
          toggleTested,
          toggleWorked,
          tabWidgetsFound: tabTriggers.length,
          tabGroupsFound,
          tabTested,
          tabWorked,
        },
        horizontalOverflowPx,
        brokenImages,
        textLength,
        linkCount,
        tableCount,
        imageCount,
      };
    });

    const layoutSimilarityPct = absBeforePngPath
      ? await computeLayoutSimilarity(context, absBeforePngPath, absPngPath)
      : null;

    const report = {
      consoleErrors,
      html5TagsFound: audit.html5TagsFound,
      svgTagsFound: audit.svgTagsFound,
      modernCssFound: audit.modernCssFound,
      inlineJsErrors: audit.inlineJsErrors,
      horizontalOverflowPx: audit.horizontalOverflowPx,
      brokenImages: audit.brokenImages,
      textLength: audit.textLength,
      linkCount: audit.linkCount,
      tableCount: audit.tableCount,
      imageCount: audit.imageCount,
      fileSizeBytes,
      nonAsciiBytes,
    };
    if (layoutSimilarityPct !== null) {
      report.layoutSimilarityPct = layoutSimilarityPct;
    }

    console.log(JSON.stringify(report, null, 2));
  } finally {
    await browser.close();
  }
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
