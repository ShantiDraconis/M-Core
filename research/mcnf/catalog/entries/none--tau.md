# None^tau

ID: MCNF-104 | Family: None

## Nature and domain
time, dependency — stopping functional.

## Generator
inf{T*−t:Q_j(t)>ε₀}

## Value and behavior
trajectory-dependent

## Admissible operators
inspect, type-check and evaluate according to stated domain.

## Laws and boundary cases
If Q(t)=1−t/T*, 0≤t≤T*, and 0<ε₀<1, the infimum equals T* ε₀. This is illustrative, not a PDE trajectory.

## Closure conditions
supply Q,T*, threshold, domain.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/M-Core/blob/0f164b787a1530386efb8a7d80631583b6f3bb61/python/m_core/axioms.py)

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
source-linked specification; proof status as stated. This catalog is not a kernel certificate.

## Related
- [None](none.md)
- [None^eps0](none--eps0.md)
- [None^phi](none--phi.md)
- [None^limit](none--limit.md)
- [None^g](none--g.md)
- [None^sqrt](none--sqrt.md)
- [None^pi](none--pi.md)
