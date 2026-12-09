FROM node:22-bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates zstd && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan.sh && sh /tmp/elan.sh -y --default-toolchain leanprover/lean4:v4.35.0 && lean --version
WORKDIR /app
COPY atk-kernel/mcnf/ ./atk-kernel/mcnf/
COPY atk-kernel/scripts/ ./atk-kernel/scripts/
COPY atk-kernel/ATK/ ./atk-kernel/ATK/
RUN mkdir -p /data && chmod +x /app/atk-kernel/mcnf/math_worker.mjs
CMD ["sh","-c","sh atk-kernel/mcnf/formal/verify.sh && node atk-kernel/mcnf/guided_batch.mjs"]
