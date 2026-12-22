# Oops^timeout

ID: MCNF-140 | Family: Oops

## Nature and domain
proof, interrupt, time — proof search.

## Generator
budget expired

## Value and behavior
search state

## Admissible operators
inspect goal, dependencies, proof term, axioms; discharge only with evidence.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
resume or change method.

## Evidence and producer
No individual repository occurrence is asserted.

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
proposed or standard semantic specification; not mined occurrence. This catalog is not a kernel certificate.

## Related
- [Oops](oops.md)
- [Oops^Isabelle](oops--isabelle.md)
