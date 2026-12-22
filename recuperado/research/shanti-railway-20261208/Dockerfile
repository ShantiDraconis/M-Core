FROM node:22-bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates zstd git build-essential && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan.sh && sh /tmp/elan.sh -y --default-toolchain leanprover/lean4:v4.19.0 && elan toolchain install leanprover/lean4:v4.34.1 && elan run leanprover/lean4:v4.19.0 lean --version && elan run leanprover/lean4:v4.34.1 lean --version
WORKDIR /app
COPY . .
RUN mkdir -p /data && chmod +x /app/atk-kernel/mcnf/math_worker.mjs
CMD ["sh","atk-kernel/mcnf/formal/a30_pipeline.sh"]
