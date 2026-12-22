# A0 Block B GREEN certificate

Status: GREEN

Stage: A0-PREAUDIT / Block B — Mordell–Weil finite-generation and algebraic-rank availability audit.

Certified commit: `785df53c9ba18afa887c730830ac1683196d747b`

Workflow: `a0-preaudit`
Run ID: `35166980891`
Job: `preaudit`
Job ID: `105030154897`
Conclusion: `success`

Frozen ref: `frozen/a0-block-b-green-785df53c`

Environment:
- Lean: `leanprover/lean4:v4.19.0`
- Mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- runner: `ubuntu-24.04`

Verified gates:
1. checkout
2. pinned Lean installation
3. immutable pin verification
4. isolated `lake update`
5. exact Mathlib revision verification
6. Block A real Lean checks
7. Block B fail-closed pinned-tree audit

Epistemic result:
- The generic Mathlib finite-generation machinery is not itself a Mordell–Weil theorem for rational points of an elliptic curve.
- The Block B audit found no candidate Mordell–Weil finite-generation or elliptic-curve algebraic-rank implementation matching the audited patterns in the pinned Mathlib tree.
- Therefore this certificate records an availability/absence audit only. It does not prove Mordell–Weil, define the final BSD algebraic-rank interface, or prove any part of BSD.

Preservation rule: the frozen ref points exactly to the certified code SHA and must never be moved.
