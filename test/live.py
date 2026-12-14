"""Exercise the deployed vintage HTTP service with an optional private test page."""
import argparse
import http.client
import re
import time
from urllib.parse import urlencode


MAC = 'Mozilla/4.0 (compatible; MSIE 5.0; Mac_PowerPC)'
PC = 'Mozilla/4.0 (compatible; MSIE 6.0; Windows 98)'
MODERN = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) Chrome/131.0.0.0'
VERIFIED = 'lean4-html401-us-ascii'


class Viewer:
    def __init__(self, host, agent=MAC):
        self.host = host
        self.agent = agent
        self.cookie = ''

    def visit(self, path, *, status=200, method='GET', data=None, verified=False):
        started = time.monotonic()
        conn = http.client.HTTPConnection(self.host, timeout=85)
        conn._http_vsn = 10
        conn._http_vsn_str = 'HTTP/1.0'
        headers = {'User-Agent': self.agent, 'Host': self.host}
        if self.cookie:
            headers['Cookie'] = self.cookie
        if data:
            headers['Content-Type'] = 'application/x-www-form-urlencoded'
        try:
            conn.request(method, path, body=data, headers=headers)
            res = conn.getresponse()
            body = res.read()
            print(f'{method} {path.split("?")[0]} {res.status} {len(body):,} bytes '
                  f'{time.monotonic() - started:.2f}s', flush=True)
            assert res.status == status, (res.status, status)
            if verified:
                assert res.getheader('x-html2000-verified') == VERIFIED
                assert body.isascii()
            if method == 'HEAD':
                assert body == b''
            if res.getheader('set-cookie'):
                self.cookie = res.getheader('set-cookie').split(';')[0]
            return body
        finally:
            conn.close()

    def go(self, url):
        return self.visit('/go?' + urlencode({'u': url}), verified=True)


def basic(host):
    modern = Viewer(host, MODERN)
    for path in ['/', '/go?u=example.com']:
        assert b'Older browser required' in modern.visit(path)
    modern.visit('/', method='HEAD')
    modern.visit('/form?fid=f0', status=405, method='POST')
    modern.visit('/classic/', status=404)
    for ua in (MAC, PC, 'Classilla/9.3'):
        viewer = Viewer(host, ua)
        assert b'Portal Ready' in viewer.visit('/', verified=True)
        assert not viewer.cookie
    viewer.visit('/', method='HEAD', verified=True)
    assert b'Portal Ready' in viewer.visit('/home', verified=True)
    assert b'Portal Ready' in viewer.visit('/go?u=', verified=True)
    viewer.visit('/classic/config.json', status=404)
    viewer.visit('/classic/windows98.img', status=404)
    viewer.visit('/go?u=http://127.0.0.1/', status=400)
    viewer.visit('/go?u=example.org', method='HEAD', status=405)
    viewer.visit('/img?u=https://example.org/image', status=410)
    viewer.visit('/reload', status=410)
    viewer.visit('/favicon.ico', status=404)
    viewer.cookie = 'os9x=' + '0' * 32
    viewer.visit('/back', status=410)
    assert b'Portal Ready' in viewer.visit('/?u=example.com', verified=True)
    assert b'Older browser required' in modern.visit('/')


def journey(host, page, svg):
    viewer = Viewer(host)
    body = viewer.go(page)
    assert b'Fixture landing' in body and viewer.cookie.startswith('os9x=')
    asset = re.search(rb'/assets/[a-z]+_[a-f0-9]+\.png', body)
    assert asset, 'Missing rasterized SVG'
    asset_path = asset[0].decode('ascii')
    assert viewer.visit(asset_path).startswith(b'\x89PNG\r\n')
    assert viewer.visit('/img?' + urlencode({'u': svg})).startswith(b'\x89PNG\r\n')
    viewer.visit('/img?' + urlencode({'u': page}), status=502)
    click = re.search(rb'/click\?cid=c\d+', body)
    assert click, 'No click route'
    body = viewer.visit(click[0].decode('ascii'), verified=True)
    assert b'Button worked' in body
    forms = re.findall(rb'/form\?fid=f\d+', body)
    assert len(forms) == 2, 'Missing form routes'
    body = viewer.visit(forms[0].decode('ascii'), method='POST', data='q=Vintage+HTTP', verified=True)
    assert b'Sent Vintage HTTP' in body
    assert b'Fixture landing' in viewer.visit('/reload', verified=True)
    body = viewer.visit(forms[1].decode('ascii') + '&q=OS9X', verified=True)
    assert b'Example Domain' in body
    assert b'Fixture landing' in viewer.visit('/back', verified=True)
    assert b'Example Domain' in viewer.go('https://example.com/')
    assert b'Fixture landing' in viewer.visit('/back', verified=True)
    other = Viewer(host, PC)
    assert b'Example Domain' in other.go('https://example.com/')
    assert other.cookie and other.cookie != viewer.cookie
    other.visit(asset_path, status=404)
    assert b'Example Domain' in other.visit('/reload', verified=True)
    assert b'Fixture landing' in viewer.visit('/reload', verified=True)


def full(host, bucket):
    # These short-lived fixtures stay private. Never log their presigned URLs or cookies.
    import uuid
    import boto3
    from botocore.config import Config
    s3 = boto3.client('s3', region_name='us-east-1', config=Config(signature_version='s3v4'))
    prefix = 'check/' + str(uuid.uuid4())
    svg = '<svg xmlns="http://www.w3.org/2000/svg" width="56" height="56"><circle cx="28" cy="28" r="23" fill="red"/></svg>'
    page = f"""<!doctype html><html><head><title>Fixture</title></head><body>
    <main><p>Fixture landing</p>{svg}<p id="state">Before</p>
    <button onclick="document.getElementById('state').textContent='Button worked'">Apply</button>
    <form onsubmit="event.preventDefault(); document.getElementById('state').textContent='Sent '+this.q.value">
    <input name="q" type="text"><button type="submit">Send</button></form>
    <form method="get" action="https://example.com/">
    <input name="q" type="text"><button type="submit">Visit</button></form></main></body></html>"""
    created = []
    urls = []
    try:
        for name, content_type, content in [('page.html', 'text/html', page), ('img.svg', 'image/svg+xml', svg)]:
            args = dict(Bucket=bucket, Key=prefix + '/' + name)
            response = s3.put_object(**args, Body=content.encode(), ContentType=content_type)
            created.append({**args, 'VersionId': response['VersionId']})
            urls.append(s3.generate_presigned_url('get_object', Params=args, ExpiresIn=600))
        journey(host, *urls)
    finally:
        for obj in created:
            s3.delete_object(**obj)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('host')
    parser.add_argument('--fixture-bucket', help='Versioned private OS9X bucket. Requires boto3.')
    parser.add_argument('--basic-only', action='store_true')
    args = parser.parse_args()
    basic(args.host)
    if args.fixture_bucket:
        full(args.host, args.fixture_bucket)
    elif not args.basic_only:
        assert b'Example Domain' in Viewer(args.host).go('https://example.com/')
