# Axiom Gates

Axiom gates are temporary assumptions required while the explicit Weil formula is incomplete. Each gate has an ID, scope, and removal target milestone. Backends must refer to these IDs instead of introducing ad-hoc axioms.

Process:
1. Declare the gate in `gates.yaml`.
2. Reference the gate ID in the backend stub (Lean/Coq/Isabelle/Agda).
3. CI tracks open gates; closing a gate requires updating `gates.yaml` and the backend files.
