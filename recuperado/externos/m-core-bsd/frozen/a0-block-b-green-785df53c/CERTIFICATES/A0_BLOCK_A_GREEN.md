# A0 Block A — GREEN Certificate

Status: GREEN
Stage: A0-PREAUDIT / Block A
Certified commit: `f064a512d4592ceac1b66ffa3198f16df244b7a8`
Workflow: `a0-preaudit`
Run ID: `35161105508`
Job: `preaudit`
Job ID: `105011796782`
Conclusion: `success`
Frozen ref: `frozen/a0-block-a-green-f064a512`

## Gates executed

- Install pinned Lean toolchain — SUCCESS
- Verify immutable pins — SUCCESS
- Resolve isolated manifest — SUCCESS
- Verify resolved Mathlib revision — SUCCESS
- A-block real `#check` — SUCCESS

## Environment

- Lean: `leanprover/lean4:v4.19.0`
- Mathlib pin: `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- A0 is isolated from the previously frozen MCore chain.

## Epistemic scope

This certificate establishes only that the Block A preaudit harness and its current checks execute successfully in the pinned environment. It does not prove BSD and does not by itself promote every checked object or theorem to `canonicalInMathlib`; individual promotion still requires the preaudit evidence criteria, including qualified identifiers and axiom/proof audit where applicable.
