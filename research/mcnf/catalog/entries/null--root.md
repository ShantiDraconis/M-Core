# NULL^root

ID: MCNF-091 | Family: NULL

## Nature and domain
proof, dependency — terminal certificate.

## Generator
SHA-256 of verified payload

## Value and behavior
not issued in source snapshot

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
Legacy code emits the hash only when universal and closed_math and n_incons==0. Payload: sources_sha256, sorted gate theorem/axiom pairs, closed_math theorem, commit. A string or tagged state cannot replace the hash as evidence. Keep existing schema consumers fail-closed.

## Closure conditions
7 gates, CLOSED_MATH, no inconsistency.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/M-Core/blob/0f164b787a1530386efb8a7d80631583b6f3bb61/atk-kernel/scripts/universal_green.py)

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
source-linked specification; proof status as stated. This catalog is not a kernel certificate.

## Related
- [NULL](null.md)
- [NULL^+](null--plus.md)
- [NULL^-](null---.md)
- [NULL^0](null--0.md)
- [NULL^epsilon](null--epsilon.md)
- [NULL^pi](null--pi.md)
- [NULL^sqrt2](null--sqrt2.md)
- [NULL^complex](null--complex.md)
- [NULL^oscillatory](null--oscillatory.md)
- [NULL^Fibonacci](null--fibonacci.md)
- [NULL^factorial](null--factorial.md)
- [NULL^closure](null--closure.md)
