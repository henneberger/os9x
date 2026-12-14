// The public internet is only reachable from this helper. Chromium and the
// renderer run in a loopback-only network namespace and use the Unix socket.
import http from 'node:http';
import net from 'node:net';
import { lookup } from 'node:dns/promises';
import { existsSync } from 'node:fs';
import { networkInterfaces } from 'node:os';
import { pathToFileURL } from 'node:url';
import { isPublicIPv4 } from './access.mjs';

export const INGRESS = '/run/renderer/app.sock';
const EGRESS = '/run/outbound/proxy.sock';
export const PROXY = 'http://127.0.0.1:3128';
const PROBE = 'http://os9x.invalid/';
let validating = false;

export async function destination(target, resolve = lookup) {
  const url = new URL(target);
  const port = Number(url.port || (url.protocol === 'https:' ? 443 : 80));
  if (!['http:', 'https:'].includes(url.protocol) || ![80, 443].includes(port) ||
      url.username || url.password || url.hostname.startsWith('[')) throw new Error('Invalid target');
  // Resolve once per connection. Pin the actual socket to the validated IPv4
  // address while preserving the HTTP Host and, for CONNECT, end-to-end TLS.
  const { address } = await resolve(url.hostname, { family: 4 });
  if (!isPublicIPv4(address)) throw new Error('Non-public destination');
  return { url, address, port };
}

function bridge(left, right) {
  left.on('error', () => right.destroy());
  right.on('error', () => left.destroy());
  left.on('close', () => right.destroy());
  right.on('close', () => left.destroy());
  left.pipe(right).pipe(left);
}

function proxyServer() {
  const proxy = http.createServer(async (req, res) => {
    try {
      if (validating && req.url === PROBE) {
        res.writeHead(200, { 'Content-Type': 'text/html' });
        return res.end('<title>OS9X validation</title><main style="display:flex"><p>Renderer ready</p>' +
          '<svg width="40" height="40"><circle cx="20" cy="20" r="15"/></svg></main>');
      }
      const { address, port, url } = await destination(req.url);
      const headers = { ...req.headers, host: url.host, connection: 'close' };
      delete headers['proxy-authorization'];
      delete headers['proxy-connection'];
      const upstream = http.request({
        host: address, port, path: url.pathname + url.search,
        method: req.method, headers, agent: false, timeout: 25_000,
      }, response => {
        res.writeHead(response.statusCode, response.headers);
        response.on('error', () => res.destroy());
        response.pipe(res);
      });
      upstream.on('timeout', () => upstream.destroy());
      upstream.on('error', () => res.destroy());
      res.on('close', () => upstream.destroy());
      req.pipe(upstream);
    } catch {
      res.writeHead(403).end();
    }
  });
  proxy.on('connect', async (req, client, head) => {
    client.on('error', () => client.destroy());
    try {
      const { address, port } = await destination('https://' + req.url);
      if (client.destroyed) return;
      const origin = net.connect({ host: address, port });
      origin.setTimeout(30_000, () => origin.destroy());
      origin.on('error', () => client.destroy());
      origin.on('connect', () => {
        client.write('HTTP/1.1 200 Connection Established\r\n\r\n');
        if (head.length) origin.write(head);
        bridge(client, origin);
      });
    } catch {
      client.end('HTTP/1.1 403 Forbidden\r\nConnection: close\r\n\r\n');
    }
  });
  return proxy;
}

// Lambda profiles the pages touched by this request on a throwaway restore.
// Exercise navigation, layout, image extraction and Lean without an external site.
async function validateImage() {
  validating = true;
  try {
    const response = await new Promise((resolve, reject) => {
      http.get({
        socketPath: INGRESS, path: '/go?u=' + encodeURIComponent(PROBE),
        headers: { 'User-Agent': 'Classilla/9.3', 'X-OS9X-Client': '127.0.0.1' },
        signal: AbortSignal.timeout(40_000),
      }, resolve).on('error', reject);
    });
    let body = '';
    for await (const chunk of response) body += chunk;
    return response.statusCode === 200 && response.headers['x-html2000-verified'] &&
      body.includes('Renderer ready') && body.includes('/assets/');
  } finally {
    validating = false;
  }
}

export function startIsolatedProxy() {
  if (Object.keys(networkInterfaces()).some(name => name !== 'lo')) {
    throw new Error('Renderer must have no external network interfaces');
  }
  net.createServer(client => bridge(client, net.connect(EGRESS))).listen(3128, '127.0.0.1');
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  proxyServer().listen({ path: EGRESS, writableAll: true });
  net.createServer(client => bridge(client, net.connect(INGRESS))).listen(8080, '0.0.0.0');
  // Only the Lambda image builder can reach this port. Snapshot the initialized server.
  http.createServer(async (req, res) => {
    if (req.url === '/aws/lambda-microvms/runtime/v1/ready') {
      return res.writeHead(existsSync(INGRESS) && existsSync(EGRESS) ? 200 : 503).end();
    }
    if (req.url === '/aws/lambda-microvms/runtime/v1/validate') {
      const success = await validateImage().catch(() => false);
      return res.writeHead(success ? 200 : 500).end();
    }
    res.writeHead(404).end();
  }).listen(9000, '0.0.0.0');
}
