# BSD F5 Habitant Certificate

Classification: F5 EQUALITY / DEFECT

Exact mathematical inhabitant:
- `BSDHabitant`
- field `rank_eq`:
  for every curve in the current concrete same-curve carrier,
  analytic order at s=1 equals Mordell-Weil rank.

Defect:
- `rankDefect H E := Nat.dist (analytic rank) (algebraic rank)`
- theorem `rank_defect_zero`

Material producer:
- `BSDRankDefectVanishing := Nonempty BSDHabitant`

Closure:
- an inhabitant of `BSDRankDefectVanishing` closes the rank-defect frontier.
- this certificate does not manufacture such an inhabitant.

ATK state:
- MATERIAL_PRODUCER_GAPS = 1
- FINAL_PROOF = READY_CONDITIONAL
- BSD_CLAIMS = 0

Scope firewall:
- the repository currently uses `ShortWeierstrassCurveQ` plus a semantic rank anchor.
- this certificate does not claim a completed equivalence with every Mathlib `EllipticCurve ℚ` object.
- refined leading coefficient and Sha finiteness are downstream and are not promoted here.
