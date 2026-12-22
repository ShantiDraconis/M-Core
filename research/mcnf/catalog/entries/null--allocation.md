# NULL^allocation

ID: MCNF-098 | Family: NULL

## Nature and domain
invalid, absence — memory.

## Generator
failed allocation

## Value and behavior
failure with size and context

## Admissible operators
inspect provenance, recover assignment, validate domain; no implicit numeric substitution.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
handle failure.

## Evidence and producer
No individual repository occurrence is asserted.

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
proposed or standard semantic specification; not mined occurrence. This catalog is not a kernel certificate.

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
