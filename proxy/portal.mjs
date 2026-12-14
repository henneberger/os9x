import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

export const LEAN_BIN = fileURLToPath(new URL('../.lake/build/bin/html2000', import.meta.url));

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

export function buildChromeBar(currentUrl, statusNote = '') {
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

function buildPortalDom(viewportWidth) {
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
    viewportWidth,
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

export function compileWithLean(computedDom) {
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
    child.stdin.on('error', reject);
    child.stdin.end(JSON.stringify(computedDom));
  });
}

export function compilePortal(viewportWidth) {
  return compileWithLean(buildPortalDom(viewportWidth));
}
