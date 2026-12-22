# BSD FINAL ROOT — Publication Manifest

## Mechanical closure

Branch: `atk/bsd-local-order-20261006`

Canonical structural root:

`lean/P06/BSD/FinalRoot.lean`

The final kernel statement is:

```lean
P06.BSD.finalRoot_iff_scientificFrontier
```

It reduces the full material BSD terminal package to exactly two scientific leaves:

1. Universal realized rank equality
2. Universal refined BSD identity

No residual partition, subdomain decomposition, forcing wrapper, hypothetical oracle,
or OPEN_MATH-to-OPEN_MATH import is below this root.

Repository-wide Lean source search at publication preparation found:

- `sorry`: 0 occurrences
- `admit`: 0 occurrences

## Structural status

- REOPEN_LOOP: CLOSED
- PARAMETER_REENTRY: CLOSED
- STRUCTURAL_GAPS: 0
- FINAL_ROOT: MATERIALIZED
- FINAL_GLOBAL_EXTERNAL: MATERIALIZED AS EXACT SCIENTIFIC FRONTIER
- OPEN_MATH_STRUCTURAL: CLOSED
- OPEN_BRIDGE_STRUCTURAL: CLOSED

## Scientific frontier

The rank leaf is

```lean
∀ E : EllipticCurveQ,
  analyticRankAtOne (G E) = MCore.BSD.genuineMordellWeilRank E
```

The refined leaf is

```lean
∀ E : EllipticCurveQ,
  RefinedBSDIdentity (refined E)
```

These are not replaced by axioms, `sorry`, `admit`, or hidden hypotheses.
They are the exact scientific endpoint consumed by FINAL_ROOT.

## Certification rule

FINAL_ROOT may be promoted GREEN/FROZEN only after its dedicated CI and the
repository certificate succeed at the same HEAD.

The scientific leaves may be promoted to PROVEN/CERTIFIED only when Lean
contains terms inhabiting those propositions without new axioms or assumptions.
