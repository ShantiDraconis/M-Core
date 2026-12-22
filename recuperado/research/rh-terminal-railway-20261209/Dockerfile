FROM debian:bookworm-slim AS mathlib_cache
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
# Extended opt-in recovery path. Preserve the pinned dependency cache and bounded execution.
# Each completed layer is independently reusable if the builder retains its cache.
RUN sha256sum lean-toolchain lakefile.toml lake-manifest.json > /tmp/grh-pins.sha256 && timeout -k 15 5400 lake build Lib && sha256sum -c /tmp/grh-pins.sha256 && echo GRH_LIB_BUILD_PASS
RUN timeout -k 15 5400 lake build Main && sha256sum -c /tmp/grh-pins.sha256 && echo GRH_MAIN_BUILD_PASS
RUN timeout 120 lake env lean GRHAudit.lean | tee /tmp/grh-axioms.log && python3 /tmp/grh-preflight.py /tmp/grh-axioms.log && sha256sum -c /tmp/grh-pins.sha256 && echo GRH_MAIN_BUILD_AND_AXIOMS_PASS > /tmp/grh-result.txt

FROM grh_build AS atk_build
WORKDIR /home/lean/atk
COPY --chown=lean:lean atk-kernel/ ./
RUN mkdir -p .lake/packages && ln -s /home/lean/mathlib .lake/packages/mathlib && ln -s /home/lean/grh-source .lake/packages/GRH && for d in /home/lean/mathlib/.lake/packages/*; do ln -s "$d" ".lake/packages/$(basename "$d")"; done
RUN sha256sum lean-toolchain lakefile.toml lake-manifest.json > /tmp/atk-pins.sha256 && timeout -k 15 5400 lake build ATK.Terminal.RH && sha256sum -c /tmp/atk-pins.sha256
COPY --chown=lean:lean railway/rh-check.py /tmp/rh-check.py
RUN timeout 180 lake env lean RHExternalIntegrationCheck.lean | tee /tmp/rh-integration.log && python3 /tmp/rh-check.py /tmp/rh-integration.log && echo RH_INTEGRATION_PASS > /tmp/rh-result.txt
FROM debian:bookworm-slim
COPY --from=atk_build /tmp/rh-integration.log /audit/axioms.log
COPY --from=atk_build /tmp/rh-result.txt /audit/result.txt
USER nobody
CMD ["sh","-c","cat /audit/result.txt /audit/axioms.log"]
