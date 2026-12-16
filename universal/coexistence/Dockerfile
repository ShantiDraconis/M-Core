FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates git zstd && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan.sh && sh /tmp/elan.sh -y --default-toolchain none
ENV PATH="/root/.elan/bin:$PATH"
WORKDIR /app
COPY . .
RUN lean --version
RUN lake build
RUN lake env lean Coexistence.lean > /tmp/axioms.log 2>&1 && cat /tmp/axioms.log && ! grep -E 'sorryAx|declaration uses .sorry.' /tmp/axioms.log
CMD ["sh","-c","cat /tmp/axioms.log; echo COEXISTENCE_KERNEL_PASS"]
