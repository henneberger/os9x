#!/bin/sh
set -eu

# The unprivileged network helper and browser share only Unix sockets.
# The browser cannot connect directly, even for redirects, WebRTC or DNS.
if [ "${1:-}" = isolated ]; then
  ip link set lo up
  export HTTP_PROXY=http://127.0.0.1:3128 HTTPS_PROXY=http://127.0.0.1:3128 NODE_USE_ENV_PROXY=1
  exec setpriv --reuid=node --regid=node --clear-groups --no-new-privs \
    --bounding-set=-all --inh-caps=-all --ambient-caps=-all node proxy/server.mjs
fi

install -d -o nobody -m 0755 /run/outbound
install -d -o node -m 0755 /run/renderer
setpriv --reuid=nobody --regid=nogroup --clear-groups --no-new-privs \
  --bounding-set=-all --inh-caps=-all --ambient-caps=-all node proxy/network.mjs &
exec unshare --net /bin/sh /app/start.sh isolated
