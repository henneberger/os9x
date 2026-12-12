#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

case "${1:-}" in
  '') ;;
  --dry-run) ;;
  -h|--help)
    printf 'Usage: %s [--dry-run]\n' "$0"
    printf 'Defaults: AWS_PROFILE=personal AWS_REGION=us-east-1, running EC2 instance tagged Name=os9x.\n'
    printf 'Set OS9X_HOST to override discovery or OS9X_SSH_USER to override ubuntu.\n'
    exit 0
    ;;
  *) printf 'Unknown option: %s\n' "$1" >&2; exit 2 ;;
esac

profile=${AWS_PROFILE:-personal}
region=${AWS_REGION:-us-east-1}
host=${OS9X_HOST:-}
if [[ -z "$host" ]]; then
  host=$(aws ec2 describe-instances --profile "$profile" --region "$region" --no-cli-pager \
    --filters 'Name=tag:Name,Values=os9x' 'Name=instance-state-name,Values=running' \
    --query 'Reservations[].Instances[].PublicIpAddress' --output text)
  if [[ ! "$host" =~ ^[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
    printf 'Expected one running os9x instance with a public IPv4 address in %s (%s).\n' "$region" "$profile" >&2
    exit 1
  fi
fi

target="${OS9X_SSH_USER:-ubuntu}@$host"
printf 'OS9X EC2 target %s (%s, %s)\n' "$target" "$profile" "$region"
[[ ${1:-} != --dry-run ]] || exit 0

remote() { ssh -o BatchMode=yes -o StrictHostKeyChecking=accept-new -- "$target" "$@"; }

upload=$(remote 'mktemp -d /var/tmp/os9x-upload.XXXXXX')
[[ "$upload" =~ ^/var/tmp/os9x-upload\.[[:alnum:]]{6}$ ]] || exit 1
cleanup_upload() {
  remote "rm -f -- '$upload/source.tar.gz'; rmdir -- '$upload'" >/dev/null 2>&1 || true
}
trap cleanup_upload EXIT

COPYFILE_DISABLE=1 tar --no-xattrs --exclude=.DS_Store -czf - \
  lean-toolchain lakefile.toml lake-manifest.json Html2000.lean Main.lean Html2000 \
  proxy/server.mjs proxy/classic.mjs proxy/classic.html proxy/classic-viewer.js proxy/classic-network.js \
  extractor/extract.mjs extractor/package.json extractor/package-lock.json deploy \
  | remote "cat > '$upload/source.tar.gz'"

remote "sudo -n bash -s -- '$upload/source.tar.gz'" <<'REMOTE'
set -euo pipefail

app=/opt/os9x
export PATH="/opt/os9x-node/bin:$PATH"
export PLAYWRIGHT_BROWSERS_PATH=/opt/os9x-browsers

exec 9>/run/lock/os9x-deploy.lock
flock -n 9 || { printf 'OS9X deployment is already running.\n' >&2; exit 1; }
work=$(mktemp -d /opt/.os9x-deploy.XXXXXX)
stage=$work/new
backup=$work/previous
stopped=0
committed=0
cleanup() {
  status=$?
  if (( stopped && ! committed )); then
    systemctl stop os9x || true
    if [[ -d "$backup" ]]; then
      if [[ -e "$app" ]]; then mv "$app" "$work/failed" || return "$status"; fi
      mv "$backup" "$app" || return "$status"
    fi
    if ! systemctl start os9x; then
      printf 'Rollback could not start OS9X. Deployment files are in %s.\n' "$work" >&2
      return "$status"
    fi
    printf 'Restored the previous release.\n' >&2
  fi
  rm -rf -- "$work"
  return "$status"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM HUP

install -d -m 0755 "$stage"
tar --no-same-owner -xzf "$1" -C "$stage"
cd "$stage"

# The workspace can contain macOS-specific linker flags. Build natively on EC2.
sed -i '/^moreLinkArgs = .*platform_version/d' lakefile.toml
lean_version=$(sed -nE 's|^leanprover/lean4:(v[0-9]+\.[0-9]+\.[0-9]+(-[[:alnum:].-]+)?)$|\1|p' lean-toolchain)
[[ -n "$lean_version" ]] || { printf 'Expected a Lean release tag in lean-toolchain.\n' >&2; exit 1; }
lean_dir=/opt/os9x-lean
if [[ "$("$lean_dir/bin/lean" --version)" != "Lean (version ${lean_version#v},"* ]]; then
  lean_dir="/opt/os9x-toolchains/$lean_version"
  if [[ ! -x "$lean_dir/bin/lake" ]]; then
    lean_archive="lean-${lean_version#v}-linux.tar.zst"
    curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/$lean_version/$lean_archive" -o "$work/$lean_archive"
    install -d /opt/os9x-toolchains "$work/lean"
    tar --zstd -xf "$work/$lean_archive" -C "$work/lean" --strip-components=1
    mv "$work/lean" "$lean_dir"
  fi
fi
if [[ -d "$app/.lake" ]] && cmp -s lean-toolchain "$app/lean-toolchain"; then cp -a "$app/.lake" .; fi
"$lean_dir/bin/lake" build html2000

if [[ -d "$app/extractor/node_modules" ]] && cmp -s extractor/package.json "$app/extractor/package.json" \
    && cmp -s extractor/package-lock.json "$app/extractor/package-lock.json"; then
  cp -a "$app/extractor/node_modules" extractor/
else
  npm ci --prefix extractor
  DEBIAN_FRONTEND=noninteractive node extractor/node_modules/playwright-core/cli.js install --with-deps chromium --only-shell
fi
node --check proxy/server.mjs

# Keep the live release in place until the replacement is built.
cd /opt
stopped=1
systemctl stop os9x
mv "$app" "$backup"
mv "$stage" "$app"
systemctl start os9x
for ((attempt = 0; attempt < 30; attempt++)); do
  if curl -fsS --max-time 2 --user-agent 'Mozilla/4.0 (compatible; MSIE 6.0; Windows 98)' \
      http://127.0.0.1:2000/ >/dev/null 2>&1; then
    committed=1
    printf 'OS9X is live at http://os9x.com/.\n'
    exit 0
  fi
  sleep 1
done
journalctl -u os9x -n 20 --no-pager >&2
exit 1
REMOTE
