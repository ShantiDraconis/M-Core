# Sorry^PNP

ID: MCNF-132 | Family: Sorry

## Nature and domain
proof, dependency, asymptotic — P vs NP.

## Generator
SATNotInP M.cx M.sat

## Value and behavior
O4 open in snapshot; growth dominance alone insufficient

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
Growth comparison example: n^k/2^n→0 for each fixed k (ratio test). This separates two growth functions, not P and NP; the target requires lower bounds over all polynomial-time algorithms for SAT.

## Closure conditions
prove lower bound for all relevant machines.

## Evidence and producer
[Original source](https://github.com/ShantiDraconis/M-Core/blob/0f164b787a1530386efb8a7d80631583b6f3bb61/atk-kernel/scripts/terminal_gates.json)

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
source-linked specification; proof status as stated. This catalog is not a kernel certificate.

## Related
- [Sorry](sorry.md)
- [Sorry^tail](sorry--tail.md)
- [Sorry^absorption](sorry--absorption.md)
- [Sorry^evolution](sorry--evolution.md)
- [Sorry^integrability](sorry--integrability.md)
- [Sorry^rigidity](sorry--rigidity.md)
- [Sorry^RH](sorry--rh.md)
- [Sorry^Beal](sorry--beal.md)
- [Sorry^NS](sorry--ns.md)
- [Sorry^Hodge](sorry--hodge.md)
- [Sorry^BSD](sorry--bsd.md)
- [Sorry^Ax](sorry--ax.md)
