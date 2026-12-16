# Targeted kernel check of the recovered minimal targets (RH external, Mordell-Weil).
# Railway: RAILWAY_DOCKERFILE_PATH=atk-kernel/gate/Dockerfile, variables TARGET_SHA=<commit> and
# optionally GATE_MODE (default selftest,minimal; the experimental BSD module runs only with
# GATE_MODE=candidates, in a separate deployment). The source commit is read from
# RAILWAY_GIT_COMMIT_SHA and must equal TARGET_SHA. The toolchain comes from atk-kernel/lean-toolchain.
FROM debian:bookworm-slim
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git build-essential python3 zstd \
 && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
COPY . /src
WORKDIR /src/atk-kernel
CMD ["bash", "gate/run_internal_capture.sh"]
