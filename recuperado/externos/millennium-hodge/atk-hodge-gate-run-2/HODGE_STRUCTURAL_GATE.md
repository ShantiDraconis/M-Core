# HODGE_STRUCTURAL_GATE

This gate certifies only the structural logic artifact.

Required checks:

1. HODGE_STRUCTURAL_CORE.md exists.
2. HodgeStructuralCore.lean exists and contains no sorry/admit/sorryAx/axiom.
3. The Lean file defines T_alg/T_mot/T_H abstractly as nested submodules.
4. E_A, E_T and D_H are explicit quotient objects.
5. No theorem asserts universal E_A=0, E_T=0, or D_H=0.
6. HODGE_CONJECTURE remains OPEN_MATH.
7. CLAY_CLAIM remains NOT_ISSUED.
8. Any future GREEN status requires actual Lean compilation in CI plus an axiom audit.

Expected certification semantics:

- source/audit checks pass without compilation: BUILD_PENDING.
- Lean build + audit pass: GREEN.
- immutable GREEN commit tagged/recorded by repository policy: FROZEN.
- certificate manifest binds the GREEN/FROZEN SHA: CERTIFIED.

This gate MUST NOT promote BUILD_PENDING to GREEN.

Bootstrap trigger: main workflow activation verified; this line intentionally triggers the first post-installation gate run.

Execution probe: typed structural closure kernel ready for PR gate.
