FROM node:24-bookworm-slim
WORKDIR /app
ENV PLAYWRIGHT_BROWSERS_PATH=/opt/browsers
COPY extractor/package*.json extractor/
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates iproute2 util-linux \
    && npm ci --prefix extractor --ignore-scripts --no-audit --no-fund \
    && node extractor/node_modules/playwright-core/cli.js install --with-deps chromium --only-shell \
    && rm -rf /var/lib/apt/lists/* /root/.npm
COPY html2000 .lake/build/bin/html2000
RUN chmod 755 .lake/build/bin/html2000
COPY extractor/*.mjs extractor/
COPY proxy/ proxy/
COPY start.sh /app/
ENV HOST=0.0.0.0 PORT=8080 LEGACY_ONLY=1 OS9X_MICROVM=1 OS9X_ASSET_DIR=/tmp/os9x/assets HOME=/home/node
EXPOSE 8080
CMD ["/bin/sh", "/app/start.sh"]
