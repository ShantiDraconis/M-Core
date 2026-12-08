# Underflow

ID: MCNF-042 | Family: Underflow

## Nature and domain
invalid, representation, limit — finite numeric format.

## Generator
tiny inexact result under applicable format rule

## Value and behavior
subnormal or zero possible

## Admissible operators
restrict domain, compare germs, calculate limits where defined; do not assume closure of ordinary arithmetic.

## Laws and boundary cases
The generator and domain constrain evaluation. No identity with other families follows from shared labels. Preserve the original operands or goal and do not assign an unproved scalar.

## Closure conditions
retain exact value and rounding.

## Evidence and producer
No individual repository occurrence is asserted.

[Reference producers](../../../../python/m_core/explicit_producers.py) · [Index](../README.md) · [Cross-family matrix](../intersections.csv)

## Certification
proposed or standard semantic specification; not mined occurrence. This catalog is not a kernel certificate.

## Related

