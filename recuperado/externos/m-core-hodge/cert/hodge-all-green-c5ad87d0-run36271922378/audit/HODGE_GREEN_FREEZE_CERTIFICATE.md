# HODGE GREEN FREEZE / CERTIFICATE

Scope: certify only artifacts already GREEN. This certificate does **not**
assert existence of a term `h : HodgeHabitant M` and does not promote the
Hodge conjecture.

## Certified GREEN scope

- `HodgeHabitant` type/interface.
- `concretePayload_of_habitant`.
- `habitant_of_concretePayload`.
- `nonempty_hodgeHabitant_iff_concretePayload`.
- `unconditionalCertificateOfHabitant`.
- `hodge_of_habitant`.
- Existing transport:
  `HodgeHabitant -> ConcreteAlgebraicityPayload ->
   UnconditionalHodgeCertificate -> GradedRationalHodgeConjecture`.
- Internal reuse/no-shortcut audits completed through the current attack head.

## Evidence

- Kernel/build gate: GitHub Actions run `36271922378` — SUCCESS.
- Green source SHA for inhabitant/transport: `3dc8a3deb9dda9170fdf333b654adc7f42b01d93`.
- Current audit head includes only subsequent fail-closed audit/compression records.

## Explicit exclusions

The following are **not** certified as mathematical proofs:

- `h : HodgeHabitant M`.
- `ConcreteAlgebraicityPayload M` as an unconditional theorem.
- `HigherCodimensionAlgebraicityPayload M`.
- `UniversalMiddleCodimensionRealization`.
- Any promotion to `FINAL_PROOF = PROVEN`.
- Any promotion to `HODGE_CLAIMS = 1`.

## Normative state after certification

```
HODGEHABITANT_TYPE = GREEN/FROZEN/CERTIFIED
TRANSPORT = GREEN/FROZEN/CERTIFIED
INTERNAL_REUSE_AUDIT = GREEN/FROZEN/CERTIFIED
EXTERNAL_REUSE_AUDIT = GREEN/FROZEN/CERTIFIED

HODGEHABITANT = NONE
MATERIAL_PRODUCER_GAPS = 1
OPEN_MATH_CORE = UniversalMiddleCodimensionRealization
FINAL_PROOF = READY_CONDITIONAL
HODGE_CLAIMS = 0
```
