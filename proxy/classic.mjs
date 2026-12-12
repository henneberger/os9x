import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const guestDirectory = process.env.OS9X_GUEST_DIR || '/var/lib/os9x/classic';
const clientDirectory = path.dirname(fileURLToPath(import.meta.url));
const guestDisk = path.join(guestDirectory, 'windows98.img');
const guestSnapshot = path.join(guestDirectory, 'windows98-state.bin.gz');
const files = new Map([
  ['/classic/viewer.js', [path.join(clientDirectory, 'classic-viewer.js'), 'text/javascript']],
  ['/classic/network.js', [path.join(clientDirectory, 'classic-network.js'), 'text/javascript']],
  ['/classic/libv86.js', [path.join(guestDirectory, 'libv86.js'), 'text/javascript']],
  ['/classic/v86.wasm', [path.join(guestDirectory, 'v86.wasm'), 'application/wasm']],
  ['/classic/webnetwork.js', [path.join(guestDirectory, 'webnetwork.js'), 'text/javascript']],
  ['/classic/transform-stream.js', [path.join(guestDirectory, 'transform-stream.js'), 'text/javascript']],
  ['/classic/picotcp.js', [path.join(guestDirectory, 'picotcp.js'), 'text/javascript']],
  ['/classic/picotcp.wasm', [path.join(guestDirectory, 'picotcp.wasm'), 'application/wasm']],
  ['/classic/seabios.bin', [path.join(guestDirectory, 'seabios.bin'), 'application/octet-stream']],
  ['/classic/vgabios.bin', [path.join(guestDirectory, 'vgabios.bin'), 'application/octet-stream']],
  ['/classic/windows98.img', [guestDisk, 'application/octet-stream']],
  ['/classic/windows98-state.bin.gz', [guestSnapshot, 'application/octet-stream']],
]);

function sendFile(req, res, file, contentType) {
  const stat = fs.statSync(file, { throwIfNoEntry: false });
  if (!stat?.isFile()) {
    res.writeHead(404).end();
    return;
  }
  const headers = {
    'Content-Type': contentType,
    'Accept-Ranges': 'bytes',
    'Cache-Control': ['text/html', 'text/javascript'].includes(contentType) ? 'no-store' : 'public, max-age=86400',
  };
  if (file === guestSnapshot) headers['Content-Encoding'] = 'gzip';
  let start = 0;
  let end = stat.size - 1;
  let status = 200;
  if (req.headers.range) {
    const match = /^bytes=(\d+)-(\d*)$/.exec(req.headers.range);
    if (match) {
      start = Number(match[1]);
      if (match[2]) end = Math.min(Number(match[2]), end);
    }
    if (!match || start >= stat.size || start > end) {
      res.writeHead(416, { 'Content-Range': `bytes */${stat.size}` }).end();
      return;
    }
    status = 206;
    headers['Content-Range'] = `bytes ${start}-${end}/${stat.size}`;
  }
  headers['Content-Length'] = end - start + 1;
  res.writeHead(status, headers);
  if (req.method === 'HEAD') return res.end();
  const stream = fs.createReadStream(file, { start, end });
  stream.on('error', () => res.destroy());
  res.on('close', () => stream.destroy());
  stream.pipe(res);
}

export function serveClassicViewer(req, res, pathname) {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { Allow: 'GET, HEAD' }).end();
    return;
  }
  if (pathname === '/' || pathname === '/home' || pathname === '/classic/') {
    sendFile(req, res, path.join(clientDirectory, 'classic.html'), 'text/html');
  } else if (pathname === '/classic/config.json') {
    const disk = fs.statSync(guestDisk, { throwIfNoEntry: false });
    res.writeHead(disk?.isFile() ? 200 : 503, {
      'Content-Type': 'application/json',
      'Cache-Control': 'no-store',
    });
    res.end(JSON.stringify({ diskSize: disk?.size, snapshot: fs.existsSync(guestSnapshot) }));
  } else if (files.has(pathname)) {
    sendFile(req, res, ...files.get(pathname));
  } else {
    res.writeHead(404).end();
  }
}
