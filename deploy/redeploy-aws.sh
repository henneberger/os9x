#!/usr/bin/env bash
# Build once. Only the release step needs credentials.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

case "${1:-}" in
  ''|--dry-run|--release-only) ;;
  -h|--help)
    echo "Usage: $0 [--dry-run|--release-only]"
    echo "Default: build, test and deploy. --dry-run builds and tests only."
    echo "--release-only uses the archives already in build/."
    exit 0 ;;
  *) echo "Unknown option: $1" >&2; exit 2 ;;
esac

if [[ ${1:-} != --release-only ]]; then
  if grep -rnE '\bsorry\b|^axiom ' Html2000/; then
    echo 'Found sorry or custom axiom in Html2000/' >&2
    exit 1
  fi
  for source in proxy/*.mjs extractor/*.mjs gateway/*.mjs gateway/index.js deploy/*.mjs; do
    node --check "$source"
  done
  npm ci --prefix gateway --ignore-scripts --no-audit --no-fund
  node --test test/*.test.mjs
  docker buildx build --platform linux/arm64 --file deploy/compiler.Dockerfile \
    --output type=local,dest=build/compiled .
  node deploy/edge.mjs
  python3 deploy/package.py renderer
  python3 deploy/package.py gateway
fi

if [[ ${1:-} != --dry-run ]]; then
  if [[ -z ${AWS_ACCESS_KEY_ID:-} && -z ${AWS_WEB_IDENTITY_TOKEN_FILE:-} ]]; then
    export AWS_PROFILE=${AWS_PROFILE:-personal}
  fi
  python3 deploy/release.py
fi
