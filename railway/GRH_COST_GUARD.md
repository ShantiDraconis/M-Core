# GRH Compact Railway — cost and evidence guard

Status: prepared, not deployed. No M-Core terminal certificate.

- Lean v4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; external GRH 72fead102f663d5c7a407964a13dc0cf9d977207, compact edition.
- GRH proof attributed to Levent Alpöge with Claude; compact rewriting upstream. This is an external verification attempt, not an original M-Core proof.
- Existing Mathlib targeted cache: 3234 requested artifacts downloaded and decompressed; import smoke passed. Full Mathlib import in upstream Statements requires expansion. Identical Docker prefix is reused if Railway's build cache hits; no cross-service cache guarantee. Reuse checked-out Mathlib and its eight exact dependencies through links in standalone GRH workspace.
- First attempt: 2700 seconds for lake build Main, 120 seconds for axiom check, separate 600 seconds for full Mathlib cache recovery, clone and toolchain timeouts. Total platform build time may exceed free-plan 60-minute limit. No automatic retry. No automatic worker execution, paid VM, volume, or plan upgrade.
- Runtime final image contains only audit output; no Lean process in the runtime. Target 1 vCPU / 0.5 GB, one replica, restart NEVER. Previous Lean runtime failed to create a thread at low runtime limits, although its build test passed.
- Official cost docs: https://docs.railway.com/pricing/plans and https://docs.railway.com/pricing/cost-control. Service builds free under documented pricing; runtime usage, subscription, and other resources not necessarily free.
- Proposed workspace compute email alert USD 5, hard limit USD 10 (CLI minimum nonzero values). If already on Free, retain the lower included-resource stop instead of upgrading. Verify existing plan and hard limit on dashboard before accepting deploy. No connector action available to set workspace financial cap; do not mistake replica limits for financial cap.
- No status promotion on success. Audit five external theorem axiom outputs, then separately compile and audit ATK.Terminal.RH. The external artifact's README reports 1–2 hours on 12 cores and 24 GB RAM, so bounded attempt may time out. No claim of independent kernel replay or comparator certification.
