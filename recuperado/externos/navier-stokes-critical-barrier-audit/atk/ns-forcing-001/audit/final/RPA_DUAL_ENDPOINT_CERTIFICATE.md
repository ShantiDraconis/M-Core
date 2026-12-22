# RPA Dual Endpoint Certificate

Status: SOURCE_READY / BUILD_PENDING

Branch: `atk/ns-forcing-001`
Formal source: `open_math/RPA_MinimalChain.lean`
Source commit: `37a1314404843c3dc55685f4198c62ba6a5fb803`

## Dual endpoint model

The certified RPA state preserves two distinct endpoint positions:

- `OPEN_ENDPOINT` = `EndpointPosition.openPos`
- `CLOSED_ENDPOINT` = `EndpointPosition.closedPos`

with the kernel theorem:

`openPos_ne_closedPos`

The certified state is:

`DualEndpointState Open Closed`

containing simultaneously:

- an `Open` witness;
- a `Closed` witness;
- a logical identity `Open ↔ Closed`.

Thus the two endpoints remain positionally distinct while their logical
content is preserved across the transition.

## Canonical chain

The formal chain is:

`OPEN_ENDPOINT + CLOSED_ENDPOINT`
`= DUAL_ENDPOINT_STATE`
`= OPEN_MATH + CLOSED_MATH`
`= OPEN_BRIDGE + CLOSED_BRIDGE`
`= MATH`
`= FINAL_ROOT`
`= GLOBAL_EXTERNAL_CERTIFICATE`

In Lean these equalities are represented as definitional aliases / iff views
of the same certified dual-transition content.

## Certification rule

A global certificate exists only from a simultaneous dual state containing
both witnesses and the logical equivalence.  An OPEN witness alone is
insufficient; a CLOSED witness alone is insufficient.

## Scope

This certificate validates the RPA transition architecture itself.  It does
not manufacture the unresolved material Navier--Stokes analytic witness.
