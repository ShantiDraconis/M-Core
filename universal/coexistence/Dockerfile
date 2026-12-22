FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates git zstd && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan.sh && sh /tmp/elan.sh -y --default-toolchain none
ENV PATH="/root/.elan/bin:$PATH"
WORKDIR /app
COPY . .
RUN lean --version
RUN lake clean && lake build
RUN lake env lean AxiomAudit.lean > /tmp/axioms.log 2>&1 || { cat /tmp/axioms.log; exit 1; }
RUN cat /tmp/axioms.log && test "$(grep -Ec 'does not depend on any axioms|depends on axioms:' /tmp/axioms.log)" -eq 138 && ! grep -E 'sorryAx|declaration uses .sorry.' /tmp/axioms.log && awk '/depends on axioms:/{s=$0; sub(/^.*depends on axioms: *\[/,"",s); sub(/\].*$/,"",s); n=split(s,a,","); for(i=1;i<=n;i++){gsub(/^[ \t]+|[ \t]+$/,"",a[i]); if(a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") exit 1}}' /tmp/axioms.log
CMD ["sh","-c","cat /tmp/axioms.log; echo COEXISTENCE_KERNEL_PASS"]
