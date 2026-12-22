# M-Core Incremental Build Engine v0.1 — isolated research branch

Status: implemented prototype, NOT deployed. No terminal certificate. No modification of the active Dockerfile, Railway configuration, CI workflows, or mathematical sources.

## Components
- Resource profiler: affinity CPU count, cgroup v2 CPU/memory/PID limits, disk and thread setting; diagnostics only.
- DAG scheduler: delegates imports, parallel scheduling, target selection and build traces to pinned Lake; no guessed dependency graph.
- Artifact cache: preserves the native .lake/build tree in each successful Docker layer, including .olean and trace files. Cache hits are not guaranteed. No paid volume or external cache.
- Checkpoints: atomic JSON records for Lib, New and Main, keyed to pinned manifest/config, Lean source content and GRHAudit.lean; markers never cause a phase to skip Lake.
- Timeout controller: Lib 1500 s, New 1050 s, Main 150 s (2700 s nominal total, plus termination grace and separate 120 s audit). These are unbenchmarked provisional allocations, not guaranteed sufficient. A failed layer's partial artifacts may be lost; completed layers may be reused.
- Integrity auditor: preserve the existing pinned dependency preflight, verify the source fingerprint before/after each operation and reject unexpected, missing or duplicate axiom reports.
- Terminal gate: audit five external GRH declarations; accept only propext, Classical.choice, Quot.sound. External build evidence only; does not certify M-Core RH or other open problems.

## Usage
Read-only diagnostics: python3 railway/incremental/engine.py probe
Local tests: cd railway/incremental && python3 -m unittest -v
Planning: python3 /path/to/engine.py plan --root /path/to/grh-compact
The alternative railway/incremental/Dockerfile is opt-in; do not select it on Railway or build it without approval. It assumes the exact pinned upstream project, 573 Lib modules, 219 New modules and Statements/Main. It intentionally keeps the full Mathlib cache stages from the bounded original.
Local manual phase execution requires --execute, verified upstream pins, GNU timeout, Python 3.11+ and the configured Lake workspace. Use one writer per workspace and a private state directory. Do not treat JSON checkpoints or cached binaries as independent kernel certificates. The final audit imports Main and checks exact RiemannHypothesis type through the existing GRHAudit.lean; it is not a fresh independent rebuild or full statement-equivalence audit for all five theorems.

## Acceptance before adoption
1. Recheck active build; do not interrupt it.
2. Explicitly approve future build; verify actual builder quota, no paid services or volumes.
3. Compare cold and warm elapsed times on identical source/toolchain/pins; check resource telemetry and cache hit evidence.
4. Verify Lake outputs, phase exit status, dependency pins and axiom logs; independently replay terminal proof and verify original M-Core target equivalence before promotion.
5. Generalize the adapter to other M-Core packages only after their own targets and invariants are defined.

No claim of speedup is made before measurements. The phase split may increase cold-build overhead and the platform may evict layers. No new deployment or CI run is required for this commit.
