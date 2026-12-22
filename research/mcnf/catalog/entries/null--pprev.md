# NULL^Pprev

ID: MCNF-094 | Family: NULL

## Nature and domain
absence, algebra — Collatz cyclic distribution.

## Generator
P_(n−1)

## Value and behavior
n=2: (1/3,2/3); n=1 no predecessor

## Admissible operators
inspect provenance, recover assignment, validate domain; no implicit numeric substitution.

## Laws and boundary cases
L=2·3^(n−1). P(l)=Σ_{a=1}^L 2^(L−a)Q(l+a)/(2^L−1) with indices modulo L. Previous level is structurally absent at n=1. Reference producer supports n=1..6.

## Closure conditions
compute preceding level.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/M-Core/blob/0f164b787a1530386efb8a7d80631583b6f3bb61/pesquisa/testes/codigo/COLLATZ_T1_syrac.c)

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
- [NULL^root](null--root.md)
