import assert from 'node:assert/strict';
import { isAscii } from 'node:buffer';
import { VIEWPORT } from '../extractor/viewport.mjs';
import { compilePortal, compileWithLean } from '../proxy/portal.mjs';

// A title that places a UTF-8 sequence across the compiler's 64 KiB reads.
const prefix = '{"title":"';
const probe = await compileWithLean({ title: 'x'.repeat(65535 - prefix.length) + 'Ω', body: [] });
assert.ok(probe.html.includes('&#937;'));

const { html, stats } = await compilePortal(VIEWPORT.width);
assert.ok(isAscii(html));
assert.ok(html.includes('Portal Ready'));
assert.ok(stats.totalNodes > 0);
console.log(JSON.stringify({ html: html.toString('ascii'), stats }));
