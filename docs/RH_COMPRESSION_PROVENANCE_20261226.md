# RH compression — audit 2026-12-26

Status: SOURCE_ONLY_KERNEL_PENDING. No independent RH closure.

Historical source: commit cca5d4b59ee734c22f5a45c31664b57a7788fbc5, ATK/ForaDaLinha.lean and ATK/Fichas.lean. Commit message records Claude Opus 5.5 coauthorship. Historical date reported as 2026-10-14; timestamp not independently verified here.

Recovered declarations: riemann_iff_vazio, lado_direito, quarteto_fora, piso_DN, condensacao; AntiProduto.iff_vazio, descarga, contrapositivo. These are source-level evidence, not a new kernel replay.

New source: atk-kernel/ATK/CompressionAudit.lean, commit 2e00e0685c1b76ae4277830ad2b3f40b6c8e608a.

Exact algebra: D(h-3e) <= n(h-mr+e)+2δ iff nmr <= (3D+n)e+2δ-(D-n)h. No sign assumptions. Exclusion only requires the bound and a strict violating index for the actual positive residual, not all positive thresholds.

Remaining: construct admissible arithmetic family and strict escape independently; prove correspondence to the actual RH obstruction. Historical Gram and theta-lift mechanisms are not established equivalent. The new abstract exclusion is a specialization of contraposition, not a new independent arithmetic producer. No ledger decrement, no main merge, no priority claim, no build certification.
