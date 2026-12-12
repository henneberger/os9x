import { NIC } from './webnetwork.js';

const address = '10.0.2.2';
const portNumber = 6082;
const gateway = 'http://os9x.com';
const requestLimit = 2 * 1024 * 1024;

async function readRequest(reader) {
  let bytes = new Uint8Array(0);
  let request;
  let size;
  while (bytes.length <= requestLimit) {
    const { value, done } = await reader.read();
    if (done) break;
    const combined = new Uint8Array(bytes.length + value.length);
    combined.set(bytes);
    combined.set(value, bytes.length);
    bytes = combined;
    if (!request) {
      const text = new TextDecoder().decode(bytes);
      const end = text.indexOf('\r\n\r\n');
      if (end === -1) continue;
      const [first, ...lines] = text.slice(0, end).split('\r\n');
      const [method, url] = first.split(' ');
      const headers = new Headers();
      for (const line of lines) {
        const split = line.indexOf(':');
        if (split > 0) headers.append(line.slice(0, split), line.slice(split + 1).trim());
      }
      const length = Number(headers.get('content-length') ?? 0);
      if (!Number.isSafeInteger(length) || length < 0 || length > requestLimit) break;
      size = end + 4 + length;
      request = { method, url, headers, bodyStart: end + 4 };
    }
    if (bytes.length >= size) return { ...request, body: bytes.slice(request.bodyStart, size) };
  }
  throw new Error('Incomplete or oversized HTTP request.');
}

async function handleConnection(socket) {
  const writer = socket.writable.getWriter();
  const encoder = new TextEncoder();
  async function reply(status, statusText, body, headers = {}) {
    const payload = typeof body === 'string' ? encoder.encode(body) : new Uint8Array(body);
    const fields = Object.entries({ ...headers, 'Content-Length': payload.length, Connection: 'close' });
    await writer.write(encoder.encode(`HTTP/1.0 ${status} ${statusText}\r\n${fields.map(([key, value]) => `${key}: ${value}\r\n`).join('')}\r\n`));
    if (payload.length) await writer.write(payload);
  }
  try {
    const request = await readRequest(socket.readable.getReader());
    const target = new URL(request.url, `http://${address}:${portNumber}`);
    if (target.origin === `http://${address}:${portNumber}` && target.pathname === '/') {
      await reply(302, 'Found', '', { Location: gateway + '/' });
      return;
    }
    if (target.origin !== gateway || !['GET', 'POST', 'HEAD'].includes(request.method)) {
      await reply(403, 'Forbidden', 'Open http://os9x.com/ in the guest browser.', { 'Content-Type': 'text/plain' });
      return;
    }
    const headers = { 'X-OS9X-Guest': request.headers.get('user-agent') || '' };
    const type = request.headers.get('content-type');
    if (type) headers['Content-Type'] = type;
    const path = encodeURIComponent(target.pathname + target.search);
    const upstream = await fetch('/classic/fetch?path=' + path, {
      method: request.method,
      headers,
      body: request.method === 'POST' ? request.body : undefined,
      cache: 'no-store',
      redirect: 'error',
    });
    await reply(upstream.status, upstream.statusText, await upstream.arrayBuffer(), {
      'Content-Type': upstream.headers.get('Content-Type') || 'text/plain',
    });
    self.postMessage({ ready: upstream.ok && target.pathname === '/' });
  } catch (error) {
    await reply(502, 'Bad Gateway', 'Could not reach OS9X.', { 'Content-Type': 'text/plain' }).catch(() => {});
  } finally {
    await writer.close().catch(() => {});
  }
}

self.addEventListener('message', async ({ data: { port } }) => {
  const nic = await new NIC(undefined, new Uint8Array([34, 250, 80, 37, 2, 130]));
  nic.addIPv4(address);
  nic.startDHCPServer(address, '255.255.255.0');
  nic.addARPEntry(new Uint8Array([0, 34, 21, 16, 17, 18]), new Uint8Array([10, 0, 2, 100]));
  nic.readable.pipeTo(new WritableStream({ write(frame) { port.postMessage(frame); } })).catch(console.error);
  new ReadableStream({ start(controller) { port.onmessage = ({ data }) => controller.enqueue(data); } })
    .pipeTo(nic.writable).catch(console.error);
  const reader = new nic.TCPServerSocket({ localPort: portNumber, localAddress: address }).readable.getReader();
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    handleConnection(value).catch(console.error);
  }
}, { once: true });
