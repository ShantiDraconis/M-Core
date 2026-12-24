FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
SHELL ["/bin/bash", "-o", "pipefail", "-c"]
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 && rm -rf /var/lib/apt/lists/*
RUN useradd -m -s /bin/bash lean
USER lean
ENV HOME=/home/lean
ENV PATH="/home/lean/.elan/bin:${PATH}"
WORKDIR /home/lean/app
COPY --chown=lean:lean atk-kernel/lean-toolchain ./lean-toolchain
RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v4.35.0" && curl -fsSL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz && echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  /tmp/elan.tar.gz" | sha256sum -c - && tar xzf /tmp/elan.tar.gz -C /tmp && /tmp/elan-init -y --default-toolchain none && rm -f /tmp/elan.tar.gz /tmp/elan-init && timeout 300 elan toolchain install "$(cat lean-toolchain)" && lean --version && lake --version
COPY --chown=lean:lean railway/LeanSmoke.lean ./LeanSmoke.lean
RUN lean LeanSmoke.lean | tee /tmp/lean-smoke.log && grep -F "'shantiSmoke' does not depend on any axioms" /tmp/lean-smoke.log && printf '%s\n' 'LEAN_TOOLCHAIN_SMOKE_PASS; NO_MATHLIB_OR_GRH_BUILD; NO_TERMINAL_CERTIFICATE'
CMD ["bash","-c","lean --version && lake --version && timeout 30 lean LeanSmoke.lean && echo LEAN_SMOKE_RUNTIME_COMPLETE"]
