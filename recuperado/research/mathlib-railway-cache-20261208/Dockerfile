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
# Recover only the RH-relevant Mathlib module and its transitive imports.
# Do not build Mathlib from source or fetch GRH.
WORKDIR /home/lean
RUN timeout 180 git clone --no-checkout --filter=blob:none https://github.com/leanprover-community/mathlib4.git mathlib && cd mathlib && timeout 180 git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679 && test "$(git rev-parse HEAD)" = "56a005855ea17e0b0958f73ec801ae140b0a1679" && test "$(cat lean-toolchain)" = "leanprover/lean4:v4.35.0" && echo MATHLIB_PIN_VERIFIED
WORKDIR /home/lean/mathlib
RUN timeout 480 lake exe cache get Mathlib.NumberTheory.LSeries.RiemannZeta && test -s .lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean && git diff --exit-code -- lean-toolchain lake-manifest.json && echo MATHLIB_TARGET_CACHE_PRESENT
COPY --chown=lean:lean railway/MathlibSmoke.lean ./MathlibSmoke.lean
RUN timeout 60 lake env lean MathlibSmoke.lean | tee /tmp/mathlib-smoke.log && grep -F 'MATHLIB_IMPORT_SMOKE_PASS' /tmp/mathlib-smoke.log
CMD ["bash","-c","timeout 60 lake env lean MathlibSmoke.lean && echo MATHLIB_RUNTIME_COMPLETE"]
