"""Produce reproducible, allowlisted source archives for both Lambda deployments."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]


def package(kind, files):
    target = ROOT / 'build' / (kind + '.zip')
    with ZipFile(target, 'w') as archive:
        for name, source in sorted(files.items()):
            info = ZipInfo(name)
            info.external_attr = (0o100755 if name == 'html2000' else 0o100644) << 16
            archive.writestr(info, (ROOT / source).read_bytes(), compress_type=ZIP_DEFLATED)
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    print(f'{kind}/{digest}.zip')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('gateway', 'renderer'))
    kind = parser.parse_args().kind
    if kind == 'renderer':
        package(kind, {
            'Dockerfile': 'deploy/renderer/Dockerfile',
            'start.sh': 'deploy/renderer/start.sh',
            'html2000': 'build/compiled/html2000',
            **{f'proxy/{name}.mjs': f'proxy/{name}.mjs' for name in ('server', 'portal', 'access', 'network')},
            **{f'extractor/{name}': f'extractor/{name}' for name in (
                'extract.mjs', 'viewport.mjs', 'package.json', 'package-lock.json')},
        })
    else:
        modules = ROOT / 'gateway/node_modules'
        if not (modules / '@aws-sdk/client-lambda-microvms').is_dir():
            parser.error('Run npm ci --prefix gateway first')
        package(kind, {
            'gateway/portal.json': 'build/compiled/portal.json',
            'proxy/access.mjs': 'proxy/access.mjs',
            **{f'gateway/{name}': f'gateway/{name}' for name in ('index.js', 'router.mjs', 'fleet.mjs', 'package.json')},
            **{p.relative_to(ROOT).as_posix(): p for p in modules.rglob('*')
               if p.is_file() and not p.is_symlink() and p.name != '.package-lock.json'},
        })


if __name__ == '__main__':
    main()
