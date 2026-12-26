# Typed proof synthesis, 2026-12-26

The DAG is an execution layer on top of the existing bounded research engine.
It composes real proofs, not similarity-matched statements or status labels.
The input nodes contain exact Lean targets, explicit dependencies, one common
Lean+artifact pin, proof/rebuttal candidates, and optional original-consumer
source/module/artifact checks with explicit application and exact result type.
It executes in topological order. Every node writes a unique Lean module and
then an independent module re-imports that artifact, checks the type and prints
axioms. Only propext, Classical.choice, Quot.sound are allowed. Missing,
refuted, or failed dependencies are not usable as proofs. Cycles are rejected.
No hypothesis ledger is automatically changed.

Typed composition uses {{NODE_ID}} placeholders for validated predecessor
terms. When no explicit candidate is supplied, bounded backward synthesis tries
selected imported lemmas and predecessor terms, then basic tactics, in both
proof and refutation polarities. Research-authored intermediate lemmas may be
inserted as more nodes. It is not a general theorem-proving oracle.

The artifact pin hashes the Lean executable and version plus all .olean
artifacts (including sidecars) and dynamic libraries in the ordered import
search roots and toolchain library. This conservative policy invalidates
receipts on any changed dependency. Cache entries use the node spec, pin,
engine code and prerequisite artifact hashes; every cached source/log/artifact
is rehashed. Identical accepted and failed attempts are reused. The only
supported input is trusted local snippets, not untrusted executable code.

### Reproduce
Use the same Lean and Mathlib cache and the same recovered ATK modules as the
research environment. Set MCORE_WORKSPACE to the workspace containing
root_round16/ and modern16/. Then run:

    python run_actual.py
    PYTHONPATH=. LEAN_BIN=/path/to/lean python -m unittest discover -s tests

The first command builds/pins the graph anew from the available artifacts and
compiles the exact producer terms. This does not reproduce the entire M-Core
build. The attached evidence records the original execution; paths were
normalized for portable publication and original JSON checksums retained.

### Verified results
- 8/8 new DAG tests, 8/8 original research-engine tests.
- Real vertices: Hardy 804, sign-negative 805 (dependency on 804); both apply
  original ATK consumers and compile, including #print axioms reimport.
- Multiplicity-weighted Bohr–Landau right density and reflection combine in a
  third exact proof of bilateral weighted exterior density. The composition
  uses both certified terms, not the existing bilateral theorem.
- Missing producer and intentionally wrong pin are both blocked. Cycle,
  missing/failed/refuted prerequisites, cache, source mismatch and artifact
  tamper were exercised in tests.

All these mathematics were already established before this execution; this
is a validated synthesis/replay mechanism, not a claim of new terminal
certification, not a proof of RH or P≠NP, and not a new ledger reduction.
