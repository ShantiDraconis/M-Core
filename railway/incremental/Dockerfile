FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c AS mathlib_cache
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
# Recover only the RH-relevant Mathlib module and its transitive imports.
# Do not build Mathlib from source or fetch GRH.
WORKDIR /home/lean
RUN timeout 180 git clone --no-checkout --filter=blob:none https://github.com/leanprover-community/mathlib4.git mathlib && cd mathlib && timeout 180 git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679 && test "$(git rev-parse HEAD)" = "56a005855ea17e0b0958f73ec801ae140b0a1679" && test "$(cat lean-toolchain)" = "leanprover/lean4:v4.35.0" && echo MATHLIB_PIN_VERIFIED
WORKDIR /home/lean/mathlib
RUN timeout 480 lake exe cache get Mathlib.NumberTheory.LSeries.RiemannZeta && test -s .lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean && git diff --exit-code -- lean-toolchain lake-manifest.json && echo MATHLIB_TARGET_CACHE_PRESENT
COPY --chown=lean:lean railway/MathlibSmoke.lean ./MathlibSmoke.lean
RUN timeout 60 lake env lean MathlibSmoke.lean | tee /tmp/mathlib-smoke.log && grep -F 'MATHLIB_IMPORT_SMOKE_PASS' /tmp/mathlib-smoke.log
# Expand the verified targeted cache only because GRH Statements imports all Mathlib.
RUN timeout 600 lake exe cache get && test -s .lake/build/lib/lean/Mathlib.olean && git diff --exit-code -- lean-toolchain lake-manifest.json
RUN printf 'import Mathlib\n#check RiemannHypothesis\n' > /tmp/MathlibAllSmoke.lean && timeout 90 lake env lean /tmp/MathlibAllSmoke.lean && echo MATHLIB_ALL_IMPORT_PASS

FROM mathlib_cache AS grh_build
WORKDIR /home/lean
RUN timeout 180 git clone --no-checkout --filter=blob:none https://github.com/lsernau/grh-lean.git grh-source && cd grh-source && timeout 180 git checkout --detach 72fead102f663d5c7a407964a13dc0cf9d977207 && test "$(git rev-parse HEAD)" = "72fead102f663d5c7a407964a13dc0cf9d977207"
WORKDIR /home/lean/grh-source/grh-compact
COPY --chown=lean:lean railway/grh-preflight.py /tmp/grh-preflight.py
COPY --chown=lean:lean railway/GRHAudit.lean ./GRHAudit.lean
RUN python3 /tmp/grh-preflight.py && mkdir -p .lake/packages && ln -s /home/lean/mathlib .lake/packages/mathlib && for d in /home/lean/mathlib/.lake/packages/*; do ln -s "$d" ".lake/packages/$(basename "$d")"; done
# OPT-IN TEMPLATE: not the live Dockerfile. No deployment without separate approval.
COPY --chown=lean:lean railway/incremental/engine.py /tmp/mcore-engine.py
RUN python3 /tmp/mcore-engine.py probe && python3 /tmp/mcore-engine.py plan
# Each successful RUN becomes a distinct reusable Docker layer. Lake retains its native traces.
RUN python3 /tmp/mcore-engine.py phase --phase Lib --execute
RUN python3 /tmp/mcore-engine.py phase --phase New --execute
RUN python3 /tmp/mcore-engine.py phase --phase Main --execute
RUN python3 /tmp/grh-preflight.py && python3 /tmp/mcore-engine.py audit --execute && python3 /tmp/grh-preflight.py /tmp/mcore-incremental/axioms.log
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
COPY --from=grh_build /tmp/mcore-incremental/ /audit/
USER nobody
CMD ["sh","-c","cat /audit/result.json /audit/axioms.log; echo NO_MCORE_TERMINAL_CERTIFICATE"]
