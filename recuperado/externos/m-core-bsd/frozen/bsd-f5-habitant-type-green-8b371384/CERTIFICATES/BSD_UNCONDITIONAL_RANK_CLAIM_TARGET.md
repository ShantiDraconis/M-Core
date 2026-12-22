# BSD Exact Unconditional Claim Target

Status: BUILD_PENDING

Closed negatively:
- `forall M : SameCurveRankMaps, SameCurveRankStatement M`
- reason: formally refuted by `mismatchSameCurveRankMaps`

Exact admissible unconditional producer:
- for fixed concrete canonical maps `M`,
  `UnconditionalSameCurveRankClaim M := Nonempty (SameCurveRankDirectionalCertificate M)`

Closure:
- `UnconditionalSameCurveRankClaim M`
  -> `create_same_curve_rank_theorem M C`
  -> `SameCurveRankStatement M`

Current state:
- theorem factory: enabled
- exact producer type: isolated
- canonical same-curve maps: not supplied
- unconditional producer inhabitant: not supplied
- false promotion: forbidden
