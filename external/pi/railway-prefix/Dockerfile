FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates zstd && rm -rf /var/lib/apt/lists/*
RUN curl -fL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst -o /tmp/lean.tar.zst && tar --zstd -xf /tmp/lean.tar.zst -C /opt && rm /tmp/lean.tar.zst
ENV PATH=/opt/lean-4.19.0-linux/bin:$PATH
COPY PiPrefixCertificate.lean /tmp/PiPrefixCertificate.lean
CMD ["sh", "-c", "lean --version && timeout 900 lean /tmp/PiPrefixCertificate.lean && echo PI_PREFIX_KERNEL_PASS"]
