# OS9X (Html2000)

**Live gateway:** [http://os9x.com](http://os9x.com)

OS9X is a formally verified Lean 4 compiler and retro-browser proxy that downgrades modern HTML5 / CSS3 web pages into strict **7-bit US-ASCII HTML 4.01 Transitional + Safe CSS1 + ES3 Micro-JS** for classic machines (Windows 98/2000 IE5, Mac OS 9 IE5/Classilla, etc.).

## Architecture

1. **DOM Extractor (`extractor/extract.mjs`)** — Loads a modern page in headless Chromium, resolves computed styles, honors CSS `clip`/`clip-path` and visibility rules, rasterizes inline SVGs/icons, and emits a compact JSON IR.
2. **Verified Lean 4 Compiler (`Html2000/`, `Main.lean`)** — Compiles the JSON IR into a 2.2 MB standalone native binary (`html2000`) with machine-checked proofs (`Html2000/Proofs.lean`, 0 `sorry`, 0 custom axioms):
   - Strict 7-bit US-ASCII output & HTML entity encoding
   - HTML 4.01 tag whitelist (`serialize_no_html5_tags` — never emits `<section>`, `<nav>`, `<svg>`, `<video>`, etc.)
   - Safe CSS1-only emission (no flexbox, grid, transforms, calc, or variables)
   - URL safety (rejects `javascript:`, `vbscript:`, `data:`)
   - Full-AST viewport width bounding (`allWidthsBounded`)
   - Integer-luminance contrast guard (`ensureContrast_readable`)
   - Balanced HTML tags & verified ES3 Micro-JS widgets
3. **Classic Browser Proxy (`proxy/server.mjs`)** — Serves verified HTML 4.01 over plain HTTP, proxies clicks/forms/history, and rewrites external HTTPS/WebP/AVIF/SVG images through `/img?u=...` with automatic transcoding to baseline JPEG/PNG.

## Quick Start

```bash
# 1. Build the verified Lean 4 compiler & proofs
lake build

# 2. Install Playwright extractor dependencies
cd extractor && npm ci && cd ..

# 3. Run the local retro proxy (http://127.0.0.1:2000)
node proxy/server.mjs
```

## Example Renders (1024x768)

| Site | Modern (Before) | Verified HTML 4.01 (After) |
| --- | --- | --- |
| Apple | ![Apple before](renders/apple_before.png) | ![Apple after](renders/apple_after.png) |
| BBC | ![BBC before](renders/bbc_before.png) | ![BBC after](renders/bbc_after.png) |
| GitHub | ![GitHub before](renders/github_before.png) | ![GitHub after](renders/github_after.png) |
| Stripe | ![Stripe before](renders/stripe_before.png) | ![Stripe after](renders/stripe_after.png) |
