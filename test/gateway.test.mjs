import { test } from 'node:test';
import assert from 'node:assert/strict';
import { runInNewContext } from 'node:vm';
import { Readable, Writable } from 'node:stream';
import { finished } from 'node:stream/promises';
import { code } from '../deploy/edge.mjs';
import { createGateway } from '../gateway/router.mjs';
import { createFleet } from '../gateway/fleet.mjs';
import { destination } from '../proxy/network.mjs';

const vintage = 'Mozilla/4.0 (compatible; MSIE 6.0; Windows 98)';
const modern = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) Chrome/131.0.0.0';
const cookie = '0123456789abcdef0123456789abcdef';
const address = '203.0.113.14';
function edge(ua, uri = '/', method = 'GET', extra = {}) {
  const headers = { 'user-agent': { value: ua }, 'x-os9x-client': { value: 'forged' }, ...extra };
  const event = { viewer: { ip: address }, request: { headers, uri, method, querystring: {}, cookies: {} } };
  return runInNewContext(code + '\nhandler(event)', { event });
}

test('CloudFront answers modern clients and cheap misses directly', () => {
  assert.ok(Buffer.byteLength(code) <= 10240);
  for (const ua of [modern, 'curl/8.0', 'Googlebot', 'Mozilla/5.0 Firefox/133.0', '']) {
    assert.match(edge(ua, '/go').body, /Older browser required/);
    assert.equal(edge(ua, '/', 'HEAD').body, undefined);
    assert.equal(edge(ua, '/form', 'POST').statusCode, 405);
  }
  assert.equal(edge(vintage, '/favicon.ico').statusCode, 404);
  for (const ua of [modern, vintage]) {
    assert.equal(edge(ua, '/classic/windows98.img').statusCode, 404);
    assert.equal(edge(ua, '/classic/config.json').statusCode, 404);
  }
  assert.equal(edge(vintage, '/reload').statusCode, 410);
  assert.equal(edge(vintage, '/go', 'HEAD').statusCode, 405);
  assert.equal(edge(vintage, '/go', 'GET', { 'sec-fetch-mode': { value: 'navigate' } }).statusCode, 200);
});

test('classic browsers retain plain HTTP access and a trustworthy client address', () => {
  for (const ua of [vintage, 'Mozilla/5.0 (Macintosh; PPC Mac OS 9.2; rv:1.3) Gecko/20020722',
    'Classilla/9.3', 'Lynx/2.9', 'iCab/4.0', 'Opera/9.80 Version/12.10']) {
    const result = edge(ua, '/go');
    assert.equal(result.uri, '/go', ua);
    assert.equal(result.headers['x-os9x-client'].value, address);
  }
});

test('every new outbound connection is pinned to a checked public IPv4 address', async () => {
  for (const ip of ['0.0.0.0', '127.0.0.1', '10.0.0.1', '192.168.20.11', '172.16.32.1', '169.254.169.254',
    '100.100.100.100', '198.18.0.3', '224.0.0.1', '255.255.255.255', '::1', '::ffff:127.0.0.1']) {
    await assert.rejects(destination('https://example.org/a', async () => ({ address: ip })));
  }
  for (const invalid of ['http://user:pass@site.com/', 'http://example.com:2000/', 'ftp://example.com/', 'http://[::1]/']) {
    await assert.rejects(destination(invalid, async () => ({ address: '93.184.216.34' })));
  }
  let n = 0;
  const resolve = async () => ({ address: n++ ? '127.0.0.1' : '93.184.216.34' });
  const result = await destination('http://example.org/', resolve);
  assert.equal(result.address, '93.184.216.34');
  assert.equal(result.port, 80);
  assert.equal(n, 1);
  await assert.rejects(destination('http://example.org/', resolve));
});

async function send(handler, url, { method = 'GET', ua = vintage, session, body } = {}) {
  const req = Object.assign(Readable.from(body ? [Buffer.from(body)] : []), {
    url, method, headers: {
      'user-agent': ua, 'x-os9x-client': address, cookie: session && 'os9x=' + session + '; other=private',
    },
  });
  const chunks = [];
  const res = new Writable({ write(chunk, encoding, done) { chunks.push(chunk); done(); } });
  res.writeHead = function (statusCode, headers) {
    this.headersSent = true;
    this.statusCode = statusCode;
    this.headers = new Headers(headers);
    return this;
  };
  await handler(req, res);
  await finished(res);
  return { status: res.statusCode, headers: res.headers, body: Buffer.concat(chunks) };
}

test('no renderer lookup for the home page, bots, invalid requests or missing sessions', async () => {
  let calls = 0;
  const handler = createGateway({
    portal: { html: '<html>Portal</html>', stats: {} }, log() {},
    fleet: { connect() { calls++; throw Error('Unexpected launch'); } },
  });
  for (const url of ['/', '/home', '/go', '/go?u=+']) {
    const res = await send(handler, url);
    assert.equal(res.status, 200);
    assert.equal(res.headers.get('x-html2000-verified'), 'lean4-html401-us-ascii');
    assert.equal(res.headers.has('set-cookie'), false);
  }
  assert.equal((await send(handler, '/go?u=example.org', { ua: modern })).status, 200);
  assert.equal((await send(handler, '/go?u=example.org', { method: 'HEAD' })).status, 405);
  for (const url of ['/click?cid=c0', '/form?fid=f1', '/reload', '/back', '/img?u=https://site.org/image',
    '/assets/svg_0123456789ab.png']) assert.equal((await send(handler, url)).status, 410);
  for (const url of ['/wp-login.php', '/assets/invalid.png']) assert.equal((await send(handler, url)).status, 404);
  for (const url of ['//other/go?u=example.com', '/go?u=http://127.1/', '/go?u=https://a:b@site.org/',
    '/go?u=http://[::1]', '/go?u=http://host.com:8000/', '/form?fid=invalid', '/click?cid=%22', '/img?u=none',
    '/go?u=http://100.64.1.2', '/go?u=198.18.0.4', '/go?u=https://example.localhost./', '/go?u=ftp://site.org',
    '/go?u=https://os9x.com./', '/go?u=javascript%3Atest', '/go?u=http://localhost/']) {
    assert.equal((await send(handler, url)).status, 400, url);
  }
  assert.equal(calls, 0);
});

test('proxy passes encoded targets, session cookies, form bytes, images and verified output only', async () => {
  const requests = [];
  const saved = [];
  const handler = createGateway({
    log() {},
    fleet: {
      async connect(session, start) {
        assert.equal(start, !session);
        return { resume: Boolean(session), token: 'internal' };
      },
      async remember(id) { saved.push(id); },
    },
    async request(data) {
      requests.push(data);
      return Object.assign(Readable.from([Buffer.from([0, 0x89, 0xff])]), {
        statusCode: 200, headers: {
          'x-html2000-verified': 'lean4-html401-us-ascii', 'content-type': 'image/png', 'x-private': 'secret',
          'set-cookie': data.cookie ? [] : ['os9x=' + cookie + '; Path=/; HttpOnly'],
        },
      });
    },
  });
  const target = '/go?u=https%3A%2F%2Fexample.org%2F%3Fx%3D1%26q%3D2';
  const page = await send(handler, target);
  assert.match(page.headers.get('set-cookie'), /HttpOnly/);
  assert.equal(page.headers.get('cache-control'), 'private, no-store');
  assert.equal(page.headers.has('x-private'), false);
  assert.equal(requests[0].path, target);
  assert.equal(requests[0].address, address);
  const form = 'q=os9+test%26foo%3D3&x=%C3%A9';
  await send(handler, '/form?fid=f1', { session: cookie, method: 'POST', body: form });
  assert.equal(requests[1].cookie, cookie);
  assert.equal(requests[1].body, form);
  assert.equal(requests[1].method, 'POST');
  const img = await send(handler, '/assets/svg_0123456789ab.png', { session: cookie });
  assert.deepEqual(img.body, Buffer.from([0, 0x89, 0xff]));
  assert.equal(img.headers.get('cache-control'), 'private, max-age=86400');
  assert.deepEqual(saved, [cookie, cookie]);
});

function backend() {
  const rows = new Map();
  let now = 1_000_000;
  let runs = 0;
  let dead = false;
  const db = {
    async getItem({Key}) { return { Item: rows.get(Key.id.S) }; },
    async putItem({Item, ConditionExpression, ExpressionAttributeValues}) {
      const previous = rows.get(Item.id.S);
      const expected = Object.values(ExpressionAttributeValues || {})[0]?.S;
      if (ConditionExpression && (expected ? previous?.nonce.S !== expected : previous !== undefined)) {
        throw Object.assign(new Error(), { name: 'ConditionalCheckFailedException' });
      }
      rows.set(Item.id.S, Item);
    },
  };
  const lambda = {
    async runMicrovm(args) {
      assert.equal(args.idlePolicy.maxIdleDurationSeconds, 90);
      assert.equal(args.idlePolicy.suspendedDurationSeconds, 810);
      assert.equal(args.idlePolicy.autoResumeEnabled, true);
      assert.equal(args.executionRoleArn, undefined);
      const microvmId = 'vm' + ++runs;
      return { state: 'RUNNING', microvmId, endpoint: microvmId + '.example.org', startedAt: new Date(now * 1000) };
    },
    async getMicrovm({microvmIdentifier}) {
      return { state: dead && microvmIdentifier === 'vm1' ? 'TERMINATED' : 'SUSPENDED',
        endpoint: microvmIdentifier + '.example.org', imageArn: 'renderer' };
    },
    async createMicrovmAuthToken({ allowedPorts }) {
      assert.deepEqual(allowedPorts, [{port: 8080}]);
      return { authToken: { 'X-aws-proxy-auth': 'token' } };
    },
  };
  const fleet = createFleet({ db, lambda, region: 'us-east-1', version: '1.0', image: 'renderer', table: 'table', clock: () => now });
  return { fleet, rows, expire: () => { now += 901; }, kill: () => { dead = true; }, runs: () => runs };
}

test('concurrent cold requests share one browser and expired sessions cannot restart it', async () => {
  const { fleet, rows, expire, kill, runs } = backend();
  assert.equal(await fleet.connect(cookie, false), null);
  const workers = await Promise.all(Array.from({ length: 6 }, () => fleet.connect(undefined, true)));
  assert.equal(runs(), 1);
  assert.ok(workers.every(w => w.microvmId === 'vm1' && !w.resume));
  await fleet.remember(cookie, workers[0]);
  assert.equal((await fleet.connect(cookie, false)).resume, true);
  assert.ok(!JSON.stringify([...rows.values()]).includes(cookie));
  assert.ok(!JSON.stringify([...rows.values()]).includes('token'));
  expire();
  assert.equal(await fleet.connect(cookie, false), null);
  kill();
  assert.equal((await fleet.connect(cookie, true)).microvmId, 'vm2');
  assert.equal(runs(), 2);
});
