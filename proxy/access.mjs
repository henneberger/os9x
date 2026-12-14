import { BlockList, isIPv4 } from 'node:net';

export const LEGACY_REQUIRED_HTML = `<!doctype html>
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

export function sendLegacyRequired(req, res) {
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

export function classicBrowser(req) {
  const ua = req.headers['user-agent'] || '';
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
  return versionedBrowsers.some(function (entry) {
    const match = ua.match(entry[0]);
    return match && Number(match[1]) <= entry[1];
  });
}

// Reject literal addresses before paying to launch a renderer. The outbound
// proxy applies the same policy again after DNS resolution on every connection.
const forbidden = new BlockList();
for (const subnet of [
  '0.0.0.0/8', '10.0.0.0/8', '100.64.0.0/10', '127.0.0.0/8', '169.254.0.0/16',
  '172.16.0.0/12', '192.0.0.0/24', '192.0.2.0/24', '192.88.99.0/24', '192.168.0.0/16',
  '198.18.0.0/15', '198.51.100.0/24', '203.0.113.0/24', '224.0.0.0/3',
]) {
  const [address, prefix] = subnet.split('/');
  forbidden.addSubnet(address, Number(prefix));
}

export function isPublicIPv4(address) {
  return isIPv4(address) && !forbidden.check(address);
}

export function normalizeUserUrl(raw, publicOnly = true) {
  const trimmed = (raw || '').trim();
  if (!trimmed) return null;
  if (!/^https?:\/\//i.test(trimmed) && /^(?:[a-z][\w+.-]*:\/\/|(?:data|javascript|file|vbscript):)/i.test(trimmed)) {
    throw Object.assign(new Error('Enter an HTTP or HTTPS address.'), { status: 400 });
  }
  if (/^https?:\/\//i.test(trimmed) || (!/\s/.test(trimmed) && trimmed.includes('.'))) {
    let url;
    try {
      url = new URL(/^https?:\/\//i.test(trimmed) ? trimmed : `https://${trimmed}`);
    } catch {
      throw Object.assign(new Error('Enter a valid web address.'), { status: 400 });
    }
    const host = url.hostname.replace(/\.$/, '');
    if (url.username || url.password || (publicOnly && (
      (url.port && !['80', '443'].includes(url.port)) || host.startsWith('[') ||
      !host.includes('.') || host.endsWith('.localhost') || host === 'os9x.com' ||
      (isIPv4(host) && !isPublicIPv4(host))
    ))) {
      throw Object.assign(new Error('Enter a public web address without credentials.'), { status: 400 });
    }
    return url.href;
  }
  // The portal accepts both URLs and search terms.
  return `https://duckduckgo.com/?q=${encodeURIComponent(trimmed)}`;
}

export function readPostBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', (c) => {
      size += c.length;
      if (size > 2 * 1024 * 1024) {
        reject(Object.assign(new Error('Body too large'), { status: 413 }));
        return;
      }
      chunks.push(c);
    });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}

export function sendVerifiedHtml(res, html, stats = {}, extraHeaders = {}) {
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
