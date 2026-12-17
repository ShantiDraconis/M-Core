FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git build-essential python3 zstd && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
COPY . /src
WORKDIR /src/atk-kernel
RUN sha256sum --quiet -c gate/PIN.sha256 && lake exe cache get && sha256sum --quiet -c gate/PIN.sha256
RUN printf '%s\n' SUFL.PublicClosure.residual_exclusion SUFL.PublicClosure.relative_margin SUFL.PublicClosure.normalized_step SUFL.PublicClosure.forward_margin SUFL.PublicClosure.terminal_persistence SUFL.PublicClosure.exact_threshold >/tmp/sufl.expected
RUN bash -o pipefail -c 'lake env lean ../lean/SUFL/PublicClosure.lean 2>&1 | tee /tmp/sufl.log && python3 gate/check_gate.py /tmp/sufl.log /tmp/sufl.expected && echo SUFL_KERNEL_PASS_6_OF_6'
CMD ["sh","-c","cat /tmp/sufl.log; python3 gate/check_gate.py /tmp/sufl.log /tmp/sufl.expected"]
