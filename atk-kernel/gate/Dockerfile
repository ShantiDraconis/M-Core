# Targeted kernel check of the recovered minimal targets (RH external, Mordell-Weil).
# Railway: RAILWAY_DOCKERFILE_PATH=atk-kernel/gate/Dockerfile, variables TARGET_SHA=<commit> and
# optionally GATE_MODE (default selftest,minimal; the experimental BSD module runs only with
# GATE_MODE=candidates, in a separate deployment). The source commit is read from
# RAILWAY_GIT_COMMIT_SHA and must equal TARGET_SHA. The toolchain comes from atk-kernel/lean-toolchain.
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git build-essential python3 zstd \
 && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz && echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  /tmp/elan.tar.gz" | sha256sum -c - && tar xzf /tmp/elan.tar.gz -C /tmp && /tmp/elan-init -y --default-toolchain none && rm -f /tmp/elan.tar.gz /tmp/elan-init
ENV PATH=/root/.elan/bin:$PATH
COPY . /src
WORKDIR /src/atk-kernel
CMD ["bash", "gate/run_targets.sh"]
