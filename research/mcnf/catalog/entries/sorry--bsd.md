# Sorry^BSD

ID: MCNF-134 | Family: Sorry

## Nature and domain
proof, dependency — BSD.

## Generator
RankOpen M.bsd ∧ RefinedOpen M.bsd

## Value and behavior
O6,O7 open in snapshot

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
prove both targets.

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
- [Sorry^PNP](sorry--pnp.md)
- [Sorry^Hodge](sorry--hodge.md)
- [Sorry^Ax](sorry--ax.md)
