# Integration acceptance — phase 5.1
Baseline: 43000a9c32f26d8c22da1accce20c53384cecb67.
Inventory is path-based triage, not semantic verification.
## Observed conflicts
- scripts/global_final_proof_linker.py writes three evidence files directly. Route authoritative publication through A01; preserve legacy outputs as untrusted staging until verified.
- scripts/inventory_from_log.py extracts inventory files directly. Restrict to isolated staging; validate provenance before promotion.
- python/m_core/dag.py already implements reachability. Compare semantics before replacing or wrapping.
- imports/pnp/current/agents/00-orchestrator.md describes a PNP-specific DAG, not a verified universal Shanti API.
- Existing CI uses Python 3.12 and Lean/mathlib v4.19.0. Preserve toolchain; root K15 compilation is separate from lake build.
## Acceptance gates
1. Exact import of cumulative package with SHA-256 manifest and all 100 original tests.
2. Semantic audit of all inventoried writers, agent contracts and workflows; no authoritative bypass.
3. Isolated staging, authenticated A01 writes, A07/A08 preflight, A06-only certification.
4. Real Lean build and root K15 audit, with exact declaration, transitive axioms and source commit bound to evidence.
5. Independent A10 replay; negative tests for contamination, circularity, tampering and missing evidence.
6. End-to-end reference obligation, checkpoint recovery and reproducible evidence; no terminal promotion on failure.
7. Review and merge only after validation. No claim of mathematical closure from infrastructure tests.
## Status
Inventory generated; selected files inspected. Remaining semantic review, full package import, CI and E2E pending.
