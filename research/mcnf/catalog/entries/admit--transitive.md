# Admit^transitive

ID: MCNF-137 | Family: Admit

## Nature and domain
proof, dependency — proof DAG.

## Generator
admitted dependency

## Value and behavior
set of premises

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
audit transitive closure.

## Evidence and producer
No individual repository occurrence is asserted.

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
proposed or standard semantic specification; not mined occurrence. This catalog is not a kernel certificate.

## Related
- [Admit](admit.md)
- [Admit^conditional](admit--conditional.md)
- [Admit^Coq](admit--coq.md)
