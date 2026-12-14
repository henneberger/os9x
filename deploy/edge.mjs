import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { classicBrowser, LEGACY_REQUIRED_HTML } from '../proxy/access.mjs';

// CloudFront Functions cannot import modules. Bundle just the shared predicate
// and HTML so the local server and edge use the same vintage browser policy.
function handler(event) {
  const request = event.request;
  const headers = request.headers;
  const vintage = classicBrowser({ headers: {
    'user-agent': (headers['user-agent'] || {}).value,
    'sec-fetch-mode': (headers['sec-fetch-mode'] || {}).value,
    'sec-ch-ua': (headers['sec-ch-ua'] || {}).value,
  } });
  const path = request.uri;
  const home = path === '/' || path === '/home';
  const form = vintage && path === '/form';
  const reply = {
    statusCode: 200,
    headers: { 'cache-control': { value: 'no-store' } },
  };
  if (/^\/classic(?:\/|$)/.test(path)) {
    reply.statusCode = 404;
    if (request.method !== 'HEAD') reply.body = 'Not found';
    return reply;
  }
  if (request.method !== 'GET' && !(request.method === 'HEAD' && (!vintage || home)) &&
      !(form && request.method === 'POST')) {
    reply.statusCode = 405;
    reply.headers.allow = { value: form ? 'GET, POST' : home || !vintage ? 'GET, HEAD' : 'GET' };
    return reply;
  }
  if (!vintage) {
    reply.headers['content-type'] = { value: 'text/html; charset=utf-8' };
    if (request.method !== 'HEAD') reply.body = LEGACY_REQUIRED_HTML;
    return reply;
  }
  if (home) {
    request.cookies = {};
    request.querystring = {};
  } else if (path !== '/go') {
    if (!/^\/(?:back|reload|click|form|img|assets\/(?:img|css|svg|bg)_[a-f0-9]{12}\.png)$/.test(path)) {
      reply.statusCode = 404;
      reply.body = 'Not found';
      return reply;
    }
    if (!request.cookies.os9x || !/^[0-9a-f]{32}$/.test(request.cookies.os9x.value)) {
      reply.statusCode = 410;
      reply.body = 'Session expired. Please return to the home page.';
      return reply;
    }
  }
  // Overwrite any client-supplied value. Only this distribution can invoke the origin.
  headers['x-os9x-client'] = { value: event.viewer.ip };
  return request;
}

export const code = [
  'const LEGACY_REQUIRED_HTML = ' + JSON.stringify(LEGACY_REQUIRED_HTML) + ';',
  classicBrowser.toString(),
  handler.toString(),
].join('\n');

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (Buffer.byteLength(code) > 10240) throw new Error('CloudFront Function exceeds 10 KB');
  const template = readFileSync(new URL('site.yml', import.meta.url), 'utf8');
  writeFileSync('build/site.yml', template.replace('__EDGE_CODE__', () => JSON.stringify(code)));
}
