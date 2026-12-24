FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates git zstd && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz && echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  /tmp/elan.tar.gz" | sha256sum -c - && tar xzf /tmp/elan.tar.gz -C /tmp && /tmp/elan-init -y --default-toolchain none && rm -f /tmp/elan.tar.gz /tmp/elan-init
ENV PATH="/root/.elan/bin:$PATH"
WORKDIR /app
COPY . .
RUN lean --version
RUN lake clean && lake build
RUN lake env lean AxiomAudit.lean > /tmp/axioms.log 2>&1 || { cat /tmp/axioms.log; exit 1; }
RUN cat /tmp/axioms.log && test "$(grep -Ec 'does not depend on any axioms|depends on axioms:' /tmp/axioms.log)" -eq 138 && ! grep -E 'sorryAx|declaration uses .sorry.' /tmp/axioms.log && awk '/depends on axioms:/{s=$0; sub(/^.*depends on axioms: *\[/,"",s); sub(/\].*$/,"",s); n=split(s,a,","); for(i=1;i<=n;i++){gsub(/^[ \t]+|[ \t]+$/,"",a[i]); if(a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") exit 1}}' /tmp/axioms.log
CMD ["sh","-c","cat /tmp/axioms.log; echo COEXISTENCE_KERNEL_PASS"]
