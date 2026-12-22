# FINAL_ROOT recovery status — 2026-10-01

## Canonical material route

The terminal import graph is now:

```
FinalProof.ComplexityKernel.PneqNPWitness
  -> FinalProof.FINAL_ROOT_STATEMENT
  -> FinalProof.final_root
```

`FinalProof.final_root` is a kernel-only composition theorem:

```lean
theorem final_root (w : PneqNPWitness) : FINAL_ROOT_STATEMENT
```

It does not manufacture the witness.

## Recovered / built

- material binary-language model
- material P definition
- material NP verifier and NP definition
- genuine `PneqNPWitness` structure
- `PneqNP := Nonempty PneqNPWitness`
- canonical `FINAL_ROOT_STATEMENT`
- terminal composition theorem `final_root`
- strict fail-closed endpoint miner v2
- legacy TVCON/G21 metadata route retired from the canonical import graph
- automatic hourly Final Proof Miner disabled; audit is manual-only

## Terminal state

Expected miner state:

- `PneqNPWitness`: FOUND
- `FINAL_ROOT_STATEMENT`: FOUND
- `final_root`: FOUND
- `PneqNPWitnessInhabitant`: REFERENCED_ONLY

Therefore:

```
STRUCTURAL_ROOT = BUILT
ROOT_COMPOSITION = BUILT
OPEN_MATH = PneqNPWitnessInhabitant
FINAL_UNCONDITIONAL_ROOT = NOT_ISSUED
```

The remaining obligation is not wiring or infrastructure. It is the genuine
mathematical construction of a language together with proofs that it is in NP
and not in P.
