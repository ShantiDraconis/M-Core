FROM debian:bookworm-slim
SHELL ["/bin/bash", "-o", "pipefail", "-c"]
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 && rm -rf /var/lib/apt/lists/*
RUN useradd -m -s /bin/bash lean
USER lean
ENV HOME=/home/lean
ENV PATH="/home/lean/.elan/bin:${PATH}"
WORKDIR /home/lean/app
COPY --chown=lean:lean atk-kernel/lean-toolchain ./lean-toolchain
RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v4.35.0" && curl --fail --silent --show-error --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh && bash /tmp/elan-init.sh -y --default-toolchain none && rm /tmp/elan-init.sh && timeout 300 elan toolchain install "$(cat lean-toolchain)" && lean --version && lake --version
COPY --chown=lean:lean railway/LeanSmoke.lean ./LeanSmoke.lean
RUN lean LeanSmoke.lean | tee /tmp/lean-smoke.log && grep -F "'shantiSmoke' does not depend on any axioms" /tmp/lean-smoke.log && printf '%s\n' 'LEAN_TOOLCHAIN_SMOKE_PASS; NO_MATHLIB_OR_GRH_BUILD; NO_TERMINAL_CERTIFICATE'
CMD ["bash","-c","lean --version && lake --version && timeout 30 lean LeanSmoke.lean && echo LEAN_SMOKE_RUNTIME_COMPLETE"]
