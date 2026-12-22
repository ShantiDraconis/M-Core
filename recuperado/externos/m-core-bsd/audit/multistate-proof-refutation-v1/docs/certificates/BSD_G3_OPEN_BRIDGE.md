# BSD G3 OPEN_BRIDGE certificate

Status: **BLOCKING / OPEN_BRIDGE**
Scientific promotion: **NO_MATHEMATICAL_PROMOTION**
BSD proved: **false**
BSD refuted: **false**

## Immutable inputs

- B6 frozen input: `37d27fa1379f7baf9730f16d7fc77d71f07b7714`
- final-target audit input: `1967251b57125d7d2a7de51c26f28560b3be0e27`
- `1967251...` remains `LEAN_BUILD_NOT_CERTIFIABLE_AT_THIS_CHECKPOINT`.

These references are evidence inputs only and are not modified by this certificate.

## TRUE frontier

First recorded semantic delta:

`DELTA_OPERATOR`

Required operator:

`NUMBER_FIELD_COMPLEX_SECOND_DERIVATIVE_HEIGHT_OPERATOR`

Target bridge:

`KR2_Z2_NUMBER_FIELD_CONSTRUCTION_AND_HEIGHT_IDENTITY`

Required mathematical content is a number-field / complex / rank-2 bridge connecting the normalized complex second derivative
`L^(2)(E,1)/2!` to a genuine arithmetic rank-2 height/regulator object with hypotheses, quantifiers and constants matched to the BSD target.

This certificate does **not** assert that such an operator has been proved.

## FALSE frontier

`INDEPENDENT_FALSE_WITNESS_NOT_CERTIFIED`

A FALSE closure requires an independently rigorous BSD counterexample witness. Failure to prove the TRUE route is not a FALSE witness.

## Current formal audit artifact

`lean/MCore/BackwardAudit/HypotheticalClosureOracle.lean`

It records:
- `CLOSED_MODEL != PROVED_CLOSED`;
- the eight-component semantic delta vector;
- TRUE operator mismatch;
- independent FALSE-witness requirement;
- no promotion from audit metadata to BSD.

## CI state

Current audit-branch HEAD before this certificate:
`6521fdcd4c9bc9ca2c30b7ba545268866f46c56e`

Current dense G0-G3 CI: **AWAITING_PHYSICAL_RUN**.

No current run ID or job ID is recorded because no observable pull-request workflow run has been returned for this checkpoint. Therefore this is an **OPEN_BRIDGE classification certificate**, not a mechanical-GREEN certificate.

## Literature boundary checked

The audited literature search distinguishes the required number-field complex rank-2 operator from nearby but non-identical results:
- Gross-Zagier: first-derivative/rank-1 architecture.
- Yun-Zhang higher Gross-Zagier: higher derivatives in the function-field/shtuka setting, not the required E/Q number-field operator.
- higher Kolyvagin/Iwasawa refinements: valuable arithmetic information but not, by themselves, the exact complex second-derivative height identity required here.

No exact theorem was promoted from these neighboring results.

## Minimal remaining macro-frontier

TRUE:
`NUMBER_FIELD_COMPLEX_SECOND_DERIVATIVE_HEIGHT_OPERATOR`

FALSE:
`INDEPENDENT_FALSE_WITNESS`

No G4/G5 is created merely to rename either obstruction.
