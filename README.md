# OS9X

**Bringing the modern web to vintage machines — [http://os9x.com](http://os9x.com)**

Old computers (Windows 98/2000 with IE5, Mac OS 9 with IE5 or Classilla, etc.) are locked out of today's web by four things: modern TLS/SNI, HTML5/CSS3 layout (Flexbox, Grid, variables, clipping), modern image formats (WebP, AVIF, inline SVG), and ES6+ JavaScript.

**OS9X** solves this with real, general-purpose **HTML5/CSS3 → HTML 4.01/CSS1 downgrading** — no site-specific hacks or custom scrapers — backed by a formally verified **Lean 4** compiler.

The public service accepts vintage browsers only. Open [http://os9x.com](http://os9x.com) directly on the machine and enable cookies for browsing history, forms and images. Plain HTTP exposes the page and session to anyone observing the connection. Avoid passwords and sensitive information.

CloudFront handles the browser check and caches the portal. A Lambda gateway starts Chromium on demand when a visitor opens a site or searches. See the [deployment guide](deploy/README.md) for the AWS setup, tests and cost model.

## How It Works

```
Modern Web (HTTPS / HTML5 / CSS3 / WebP / JS)
   │
   ▼  1. extractor/extract.mjs (Headless Chromium)
      Resolves computed layout, honors CSS visibility & clip/clip-path,
      rasterizes inline SVGs/icons, and emits a compact JSON IR.
   │
   ▼  2. Html2000/ (Verified Lean 4 Compiler)
      Lowers Flexbox/Grid to HTML 4.01 tables, strips modern CSS,
      bounds widths to the viewport, guards text contrast, and emits
      strict 7-bit US-ASCII HTML 4.01 Transitional + CSS1 + ES3 Micro-JS.
   │
   ▼  3. proxy/server.mjs (Plain-HTTP Retro Proxy)
      Serves verified HTML over plain HTTP, proxies clicks/forms/history,
      and routes external images through /img?u=... with automatic
      WebP/AVIF/SVG → baseline JPEG/PNG transcoding.
```

## Formal Guarantees (`Html2000/Proofs.lean`)

Verified in Lean 4 with **0 `sorry`** and **0 custom axioms**:

- **Strict 7-bit US-ASCII** output with safe HTML entity encoding and balanced tags.
- **HTML 4.01 tag whitelist** (`serialize_no_html5_tags`) — never emits `<section>`, `<nav>`, `<header>`, `<svg>`, `<video>`, `<canvas>`, etc.
- **Safe CSS1 only** — no Flexbox, Grid, transforms, `calc()`, or CSS variables.
- **URL safety** — rejects `javascript:`, `vbscript:`, and `data:` schemes.
- **Viewport width bounding** (`allWidthsBounded`) — prevents runaway horizontal overflow.
- **Readable contrast** (`ensureContrast_readable`) — guards text legibility when CSS3 gradients/overlays are stripped.

## Quick Start

```bash
# Build the verified Lean 4 compiler & check all proofs
lake build

# Install Playwright extractor dependencies
cd extractor && npm ci && cd ..

# Start the local plain-HTTP proxy (http://127.0.0.1:2000)
node proxy/server.mjs
```

## Renders (1024×768)

| Site | Modern Browser | Verified HTML 4.01 Output |
| --- | --- | --- |
| Apple | ![Apple before](renders/apple_before.png) | ![Apple after](renders/apple_after.png) |
| BBC | ![BBC before](renders/bbc_before.png) | ![BBC after](renders/bbc_after.png) |
| GitHub | ![GitHub before](renders/github_before.png) | ![GitHub after](renders/github_after.png) |
| Stripe | ![Stripe before](renders/stripe_before.png) | ![Stripe after](renders/stripe_after.png) |
