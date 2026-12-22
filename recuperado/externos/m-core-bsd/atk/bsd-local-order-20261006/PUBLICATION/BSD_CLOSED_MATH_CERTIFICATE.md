# BSD CLOSED_MATH Structural Certificate

Canonical branch: `atk/bsd-local-order-20261006`

Canonical HEAD: `9d79d01f719c28b1aea37f140845e751fad5640c`

## Lean certificates

- `P06.BSD.dagClosedCertificate`
- `P06.BSD.finalRootClosedCertificate`
- `P06.BSD.globalExternalClosedCertificate`
- `P06.BSD.noReentryCertificate`
- `P06.BSD.closedMathStructuralCertificate`
- `P06.BSD.closedMathStructural`

Source:
`lean/P06/BSD/ClosedMath.lean`

## Mechanical meaning

The certificate states only structural closure:

- FINAL_ROOT is exact.
- The terminal DAG has no remaining structural leaf below FINAL_ROOT.
- The external interface is exactly the two scientific leaves.
- The normal library graph does not re-enter `open_math` below the terminal root.
- The relevant Lean sources contain no `sorry`, `admit`, or declared `axiom`.

It does **not** assert the two scientific BSD leaves as proved unless Lean contains
terms inhabiting them without additional assumptions.

## Scientific frontier

1. Universal realized rank equality:

```lean
∀ E : EllipticCurveQ,
  analyticRankAtOne (G E) = MCore.BSD.genuineMordellWeilRank E
```

2. Universal refined BSD identity:

```lean
∀ E : EllipticCurveQ,
  RefinedBSDIdentity (refined E)
```

## CI certificate set

- CLOSED_MATH: run `37498226053`
- FINAL_ROOT: run `37498225503`
- repository certificate: run `37498225582`
- local analytic-order probe: run `37498225455`

Status at creation: **PENDING**

Promotion rule:

- all four SUCCESS at the same HEAD -> STRUCTURAL_CLOSED_MATH = GREEN
- freeze only that exact HEAD
- scientific BSD = PROVEN only after both scientific leaves are inhabited in Lean
