# SPDX-License-Identifier: Apache-2.0
FROM ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    bash ca-certificates curl python3 binutils bubblewrap zstd tar gzip coreutils \
    && rm -rf /var/lib/apt/lists/*
RUN dpkg --add-architecture amd64 && apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends libc6:amd64 libstdc++6:amd64 \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /project
