# BSD Canonical Unconditional Rank Producer

Status: BUILD_PENDING

Exact producer:
- `CanonicalSameCurveRankClaim := Nonempty CanonicalSameCurveRankPackage`

Package fields:
- `maps : SameCurveRankMaps`
- `certificate : SameCurveRankDirectionalCertificate maps`

Closure theorem:
- `canonical_package_closes_rank`
- a package yields concrete same-curve maps and the unconditional rank statement for them.

Compatibility firewall:
- legacy `RankPartWitnessContract` ranges over arbitrary `BSDArithmeticAnalyticData`;
- it cannot be used as the canonical package without an explicit map-construction bridge;
- no such bridge currently exists.

Theorem switch:
- `canonicalRankTheoremEnabled H = true` for an actual package inhabitant.

Remaining OPEN_MATH:
- construct exactly one inhabitant of `CanonicalSameCurveRankPackage`.
