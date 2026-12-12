#!/usr/bin/env node
import { spawn } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { chromium, CHROME_PATH, VIEWPORT } from '../extractor/extract.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const OUT = path.join(ROOT, 'out');
const PORT = 2042;
const BASE = `http://127.0.0.1:${PORT}`;

const HTML5_TAGS = [
  'section', 'article', 'nav', 'header', 'footer', 'main', 'aside',
  'details', 'summary', 'video', 'audio', 'canvas', 'svg', 'figure',
  'figcaption', 'mark', 'time',
];

async function waitForServer(url, timeoutMs = 15000) {
  const start = Date.now();
  while (Date.now() - start < timeoutMs) {
    try {
      const r = await fetch(url);
      if (r.ok) return;
    } catch {
      // retry
    }
    await new Promise((r) => setTimeout(r, 200));
  }
  throw new Error('Proxy server did not start in time');
}

async function auditCurrentPage(page, label, pngName) {
  const rawHtml = await page.content();
  const audit = await page.evaluate((html5List) => {
    const html5Found = [];
    for (const t of html5List) {
      if (document.querySelector(t)) html5Found.push(t);
    }
    const cssText = Array.from(document.querySelectorAll('style'))
      .map((s) => s.textContent || '')
      .join('\n');
    const modernCss = [];
    for (const pat of ['display: flex', 'display: grid', 'border-radius', 'box-shadow', 'rgba(', 'opacity:', 'expression(', 'var(']) {
      if (cssText.toLowerCase().includes(pat)) modernCss.push(pat);
    }
    const addrInput = document.querySelector('form[action="/go"] input[name="u"]');
    return {
      title: document.title,
      addressBar: addrInput ? addrInput.value : '',
      html5Found,
      modernCss,
      forms: document.querySelectorAll('form').length,
      links: document.querySelectorAll('a[href]').length,
      images: document.querySelectorAll('img').length,
      textLen: (document.body.innerText || '').trim().length,
      sampleText: (document.body.innerText || '').replace(/\s+/g, ' ').trim().slice(0, 180),
    };
  }, HTML5_TAGS);

  await page.screenshot({ path: path.join(OUT, pngName), fullPage: false });
  console.log(`\n[JOURNEY] ${label}`);
  console.log(JSON.stringify(audit, null, 2));
  if (audit.html5Found.length > 0 || audit.modernCss.length > 0) {
    throw new Error(`Compliance violation on ${label}: ${JSON.stringify(audit)}`);
  }
  return audit;
}

async function main() {
  const server = spawn('node', [path.join(__dirname, 'server.mjs')], {
    env: { ...process.env, PORT: String(PORT) },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  server.stdout.on('data', (d) => process.stdout.write(d));
  server.stderr.on('data', (d) => process.stderr.write(d));

  const clientBrowser = await chromium.launch({
    executablePath: CHROME_PATH,
    headless: true,
    args: ['--no-sandbox'],
  });

  try {
    await waitForServer(`${BASE}/`);

    // Verify raw HTTP response from `/` is strictly 7-bit US-ASCII!
    const rootRes = await fetch(`${BASE}/`);
    const rootBytes = Buffer.from(await rootRes.arrayBuffer());
    const nonAsciiRoot = Array.from(rootBytes).filter((b) => b >= 128).length;
    console.log(`[ASCII CHECK] GET / -> ${rootBytes.length} bytes, nonAscii=${nonAsciiRoot}, header=${rootRes.headers.get('x-html2000-verified')}`);
    if (nonAsciiRoot !== 0) throw new Error('Non-ASCII byte in GET /');

    const ctx = await clientBrowser.newContext({ viewport: VIEWPORT });
    const page = await ctx.newPage();
    const consoleErrors = [];
    page.on('pageerror', (e) => consoleErrors.push(e.message));

    // 0. Portal Home
    await page.goto(`${BASE}/`, { waitUntil: 'load' });
    await auditCurrentPage(page, '0. HTML2000 Verified Portal Home', 'journey_0_portal.png');

    // 1. DuckDuckGo Search Journey: click bookmark -> type query -> submit HTML 4.01 form -> results!
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      page.locator('a', { hasText: /^DuckDuckGo$/ }).first().click(),
    ]);
    await auditCurrentPage(page, '1a. DuckDuckGo Home', 'journey_1a_ddg_home.png');

    const ddgForm = page.locator('form[action^="/form"]').first();
    const ddgInput = ddgForm.locator('input[type="text"], textarea').first();
    await ddgInput.fill('lean 4 theorem prover');
    const ddgSubmit = ddgForm.locator('input[type="submit"], button[type="submit"]').first();
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      (await ddgSubmit.count()) > 0 ? ddgSubmit.click() : ddgInput.press('Enter'),
    ]);
    const ddgResAudit = await auditCurrentPage(page, '1b. DuckDuckGo Search Results ("lean 4 theorem prover")', 'journey_1b_ddg_results.png');

    // Click first external result link on DuckDuckGo results (not our toolbar!)
    const firstDdgResult = page.locator('a[href*="/go?u=https%3A%2F%2Flean-lang.org"], a[href*="/go?u=https%3A%2F%2Fen.wikipedia.org"], a[href*="/go?u=https%3A%2F%2Fgithub.com"]').first();
    if ((await firstDdgResult.count()) > 0) {
      await Promise.all([
        page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
        firstDdgResult.click(),
      ]);
      await auditCurrentPage(page, '1c. Clicked DuckDuckGo Result Link', 'journey_1c_ddg_clicked.png');
    }

    // 2. Hacker News Journey: click bookmark -> click upvote triangle -> verify vote action -> Back -> open comments!
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      page.locator('a', { hasText: /^Hacker News$/ }).first().click(),
    ]);
    await auditCurrentPage(page, '2a. Hacker News Front Page (via proxy)', 'journey_2a_hn_home.png');

    // Click first upvote link (/go?u=...vote%3Fid%3D...)
    const upvoteLink = page.locator('a[href*="vote%3Fid%3D"]').first();
    if ((await upvoteLink.count()) === 0) throw new Error('No HN upvote link found!');
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      upvoteLink.click(),
    ]);
    await auditCurrentPage(page, '2b. Clicked HN Upvote Arrow (live HN vote/login page)', 'journey_2b_hn_upvote.png');

    // Click < Back in our Year 2000 browser toolbar!
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      page.locator('a[href="/back"]').first().click(),
    ]);

    // Click first story's comments link!
    const commentsLink = page.locator('a[href*="item%3Fid%3D"]', { hasText: /comment/i }).first();
    if ((await commentsLink.count()) > 0) {
      await Promise.all([
        page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
        commentsLink.click(),
      ]);
      await auditCurrentPage(page, '2c. Opened HN Comments Thread', 'journey_2c_hn_comments.png');
    }

    // 3. Amazon Journey: click bookmark -> type "mechanical keyboard" -> submit search form -> browse results!
    await Promise.all([
      page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
      page.locator('a', { hasText: /^Amazon$/ }).first().click(),
    ]);
    await auditCurrentPage(page, '3a. Amazon Home Page', 'journey_3a_amazon_home.png');

    const amzInput = page.locator('form[action^="/form"] input[name="field-keywords"], form[action^="/form"] input[type="text"]').first();
    if ((await amzInput.count()) > 0) {
      await amzInput.fill('mechanical keyboard');
      await Promise.all([
        page.waitForNavigation({ waitUntil: 'load', timeout: 30000 }),
        amzInput.press('Enter'),
      ]);
      await auditCurrentPage(page, '3b. Amazon Search Results ("mechanical keyboard")', 'journey_3b_amazon_search.png');
    }

    console.log('\n[SUMMARY] Console errors across all journeys:', consoleErrors);
    if (consoleErrors.length > 0) {
      throw new Error(`Page errors: ${consoleErrors.join('; ')}`);
    }
  } finally {
    await clientBrowser.close().catch(() => {});
    server.kill('SIGTERM');
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
