FROM node:24-bookworm-slim AS compiler
WORKDIR /src
COPY lean-toolchain ./
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd \
    && version=$(cut -d: -f2 lean-toolchain) \
    && mkdir /opt/lean \
    && curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/$version/lean-${version#v}-linux_aarch64.tar.zst" -o lean.tar.zst \
    && tar --zstd --strip-components=1 -xf lean.tar.zst -C /opt/lean && rm lean.tar.zst
COPY lakefile.toml lake-manifest.json Html2000.lean Main.lean ./
COPY Html2000/ Html2000/
RUN sed -i '/^moreLinkArgs = .*platform_version/d' lakefile.toml && /opt/lean/bin/lake build
COPY proxy/portal.mjs proxy/
COPY extractor/viewport.mjs extractor/
COPY deploy/compile-portal.mjs deploy/
RUN node deploy/compile-portal.mjs > /portal.json

FROM scratch
COPY --from=compiler /src/.lake/build/bin/html2000 /
COPY --from=compiler /portal.json /
