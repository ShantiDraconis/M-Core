# Sorry^tail

ID: MCNF-124 | Family: Sorry

## Nature and domain
proof, dependency, asymptotic — ActualNS G1c.

## Generator
abs(Tail)≤δ_tail ν Z+a_tail Y

## Value and behavior
open; δ_tail<1−γ and a_tail∈L¹

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
G1c requires weighted exceptional-tail control, not counting percentages. Let W≥0 and K be a kernel with prescribed cancellation. A bound on measure of E alone does not bound ∫_E W|K| without uniform integrability or domination. Example E=(0,1/n), density n² on E, gives measure 1/n and integral n. Closure requires actual PDE hypotheses, kernel decomposition, weighted estimate and integration budget. No proof of the target is claimed.

## Closure conditions
prove weighted kernel and independent bound.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/navier-stokes-critical-barrier-audit/blob/3904224e49f7b2256d56ce19a5e11e7ddc93f524/audit/68_isolated_critical_signature.md)

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
source-linked specification; proof status as stated. This catalog is not a kernel certificate.

## Related
- [Sorry](sorry.md)
- [Sorry^absorption](sorry--absorption.md)
- [Sorry^evolution](sorry--evolution.md)
- [Sorry^integrability](sorry--integrability.md)
- [Sorry^rigidity](sorry--rigidity.md)
- [Sorry^RH](sorry--rh.md)
- [Sorry^Beal](sorry--beal.md)
- [Sorry^NS](sorry--ns.md)
- [Sorry^PNP](sorry--pnp.md)
- [Sorry^Hodge](sorry--hodge.md)
- [Sorry^BSD](sorry--bsd.md)
- [Sorry^Ax](sorry--ax.md)
