# RH compression — audit 2026-12-26, 12:28 UTC

**Status: ALGEBRAIC_CORE_KERNEL_OK_LEAN_4_19; CONCRETE_ATK_4_35_INTEGRATION_PENDING.** No independent RH closure.

Historical source: cca5d4b59ee734c22f5a45c31664b57a7788fbc5, ATK/ForaDaLinha.lean and ATK/Fichas.lean. Commit records Claude Opus 5.5 coauthorship. The historical Fichas logical core was replayed in isolation; original file is preserved.

CompressionAudit and CompressionWitness: exact theorem bodies checked in Lean 4.19.0 with minimal imports. CompressionTransport: instantiated the historical AntiProduto via exact FichasCore replay; proof shows escape_iff_terminal_of_bound, i.e. the required escape must be established independently. One index with nonpositive exact budget suffices if n*m>0. Balance alone allows positive r.

RHBilateralCore: 11 independently checked generic theorems including approximation iff no positive floor, witness-specific exclusion, unbounded relative loss sufficient for approximation, and counterexample to claiming universal convergence from a finite positive prefix. Concrete RHBilateral, RHIndependentReduction and RHRightEscapeCandidate are **source only** until checked with the pinned ATK 4.35 dependency closure. They are conditional mathematical criteria, not terminal proofs.

Local audit: 66 accepted declarations over 10 narrow modules (including historical replays, cross-project tests and exact P01 reuse analysis), no sorryAx or custom axiom. Full repository CI for a8c04a2 reported startup_failure on all 11 push runs. No use of external Alpöge–Claude theorem to discharge the independent coefficient producer. No priority claim.

Private certificate: M-private commit 59df101c652575c19ca83a0dfb47f91cf1e16bd8, `universe/out/compression-bilateral-delta-20261226/CERTIFICADO_PARAMETERS.json`, blob bd8c120780a9cbe0dc509eeeae95da6df86d7f74.
Independent residual: prove ∀ ε>0, ∃ N,c, residualSq N c < ε, or construct genuinely independent coefficients below each hypothetical right-zero floor. No FINAL_ROOT state change.
