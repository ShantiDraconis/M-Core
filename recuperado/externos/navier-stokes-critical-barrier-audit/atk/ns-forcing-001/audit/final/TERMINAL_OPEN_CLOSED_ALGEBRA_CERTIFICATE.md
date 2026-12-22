# NS Terminal Open/Closed Reversal Algebra Certificate

Status: SOURCE_READY / BUILD_PENDING

Branch: `atk/ns-forcing-001`
Formal source: `open_math/ActualNSToSignedGainCore/P06TerminalOpenClosedAlgebra.lean`
Source commit: `7755130b7189927bdf5701b2ebf1fa5e9038e3da`
Kernel-gate commit: `aaf0d533a3b988fface928833245d8d3d7c3a502`

## Formalized terminal algebra

The symbolic terminal relations are given a precise finite meaning:

- reversal exchanges the two extremal representatives;
- reversal is involutive;
- the terminal core is fixed by reversal;
- terminal collapse identifies each state with its reverse;
- the two extremal representatives become equal after terminal collapse;
- all states belong to one terminal-equivalence class under the collapse relation.

Thus the symbolic readings

`OPEN = CLOSED`
`OPEN = -CLOSED`
`CLOSED = -OPEN`

are certified only at the terminal quotient/collapse level.

## Material boundary

The same module imports the producer-first nontriviality firewall and proves
that terminal structural equivalence does not inhabit the deliberately
impossible `SignedGainCertificate`.

Therefore this artifact certifies the terminal algebra, but it does not by
itself certify the Navier--Stokes material endpoint.

## Promotion rule

Promote the algebra certificate to GREEN only when the targeted Lean kernel
build succeeds. Promote `OPEN_MATH`, `FINAL_ROOT`, or `GLOBAL_EXTERNAL`
only if the material endpoint itself is kernel-inhabited with no
`sorry`/`admit`/material `sorryAx`.


## Pre-collapse distinction / post-collapse identification

The terminal algebra now also proves:

- the open and closed extremal representatives are distinct before collapse;
- each extremal representative is distinct from its reversed representative;
- despite that distinction, the extremal representatives have the same terminal image;
- each non-core representative is terminally equivalent to its reverse.

This is the consistent formal reading of the requested “different before / equal at the endpoint” behavior. Raw self-inequality such as `OPEN ≠ OPEN` is not used, because it contradicts equality reflexivity.
