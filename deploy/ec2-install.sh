#!/usr/bin/env bash
set -euo pipefail

# Run as root on the Ubuntu EC2 host after copying the application to /opt/os9x.
cd /opt/os9x
export DEBIAN_FRONTEND=noninteractive
apt-get update
apt-get install -y ca-certificates curl nftables xz-utils zstd

work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
node_version=v24.24.0
node_archive="node-$node_version-linux-x64.tar.xz"
node_url="https://nodejs.org/dist/$node_version"
curl -fsSL --retry 3 "$node_url/$node_archive" -o "$work_dir/$node_archive"
curl -fsSL --retry 3 "$node_url/SHASUMS256.txt" -o "$work_dir/SHASUMS256.txt"
(cd "$work_dir" && awk -v archive="$node_archive" '$2 == archive' SHASUMS256.txt | sha256sum -c)
install -d /opt/os9x-node
tar -xJf "$work_dir/$node_archive" -C /opt/os9x-node --strip-components=1
export PATH="/opt/os9x-node/bin:$PATH"

lean_version=$(cut -d: -f2 lean-toolchain)
lean_archive="lean-${lean_version#v}-linux.tar.zst"
curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/$lean_version/$lean_archive" -o "$work_dir/$lean_archive"
install -d /opt/os9x-lean
tar --zstd -xf "$work_dir/$lean_archive" -C /opt/os9x-lean --strip-components=1
# The source checkout's linker override targets the macOS SDK.
sed -i '/^moreLinkArgs = .*platform_version/d' lakefile.toml
/opt/os9x-lean/bin/lake build html2000

npm ci --prefix extractor
export PLAYWRIGHT_BROWSERS_PATH=/opt/os9x-browsers
node extractor/node_modules/playwright-core/cli.js install --with-deps chromium --only-shell

getent passwd os9x >/dev/null || useradd --system --user-group --home-dir /var/lib/os9x --shell /usr/sbin/nologin os9x
install -m 0644 deploy/os9x.nft /etc/nftables.conf
install -m 0644 deploy/os9x.service /etc/systemd/system/os9x.service
systemctl daemon-reload
systemctl enable nftables os9x
systemctl restart nftables os9x
