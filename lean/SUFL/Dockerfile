FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git build-essential python3 zstd && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz && echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  /tmp/elan.tar.gz" | sha256sum -c - && tar xzf /tmp/elan.tar.gz -C /tmp && /tmp/elan-init -y --default-toolchain none && rm -f /tmp/elan.tar.gz /tmp/elan-init
ENV PATH=/root/.elan/bin:$PATH
COPY . /src
WORKDIR /src/atk-kernel
RUN sha256sum --quiet -c gate/PIN.sha256 && lake exe cache get && sha256sum --quiet -c gate/PIN.sha256
RUN printf '%s\n' SUFL.PublicClosure.residual_exclusion SUFL.PublicClosure.relative_margin SUFL.PublicClosure.normalized_step SUFL.PublicClosure.forward_margin SUFL.PublicClosure.terminal_persistence SUFL.PublicClosure.exact_threshold >/tmp/sufl.expected
RUN bash -o pipefail -c 'lake env lean ../lean/SUFL/PublicClosure.lean 2>&1 | tee /tmp/sufl.log && python3 gate/check_gate.py /tmp/sufl.log /tmp/sufl.expected && echo SUFL_KERNEL_PASS_6_OF_6'
CMD ["sh","-c","cat /tmp/sufl.log; python3 gate/check_gate.py /tmp/sufl.log /tmp/sufl.expected"]
