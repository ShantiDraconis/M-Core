# NaN^a/0

ID: MCNF-112 | Family: NaN

## Nature and domain
division, invalid — M-Core ratio policy.

## Generator
h=0,g≠0

## Value and behavior
NaN by legacy policy; IEEE may produce infinity

## Admissible operators
inspect, type-check and evaluate according to stated domain.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
retain operands.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/M-Core/blob/0f164b787a1530386efb8a7d80631583b6f3bb61/python/m_core/axioms.py)

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
source-linked specification; proof status as stated. This catalog is not a kernel certificate.

## Related
- [NaN](nan.md)
- [NaN^0/0](nan--0-over-0.md)
- [NaN^sqrtminus1](nan--sqrtminus1.md)
- [NaN^inf/inf](nan--inf-over-inf.md)
- [NaN^inf-inf](nan--inf-inf.md)
- [NaN^0inf](nan--0inf.md)
- [NaN^Mn](nan--mn.md)
- [NaN^quiet](nan--quiet.md)
- [NaN^signaling](nan--signaling.md)
