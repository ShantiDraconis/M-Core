# NS Terminal Gap Signature Certificate

Status: SOURCE_READY / BUILD_PENDING

Branch: `atk/ns-forcing-001`
Formal source: `open_math/ActualNSToSignedGainCore/P03TerminalGapSignature.lean`
Source commit: `30ecd749641e708daee05c051a3f2a20a07a8a8a`
Targeted run: `37503211376`

## Claim certified by this artifact

The terminal search frontier is formalized as a fixed point of the admissible
expansion operator. Once the frontier is reached, further finite expansion
does not create a new obligation.

Formally, the Lean file proves:

- `repeat_eq_terminal`
- `expansion_adds_no_new_obligation`
- `skip_terminal_bit`
- `restart_after_skip_is_same_terminal`
- `all_finite_continuations_agree`

Thus, for every finite continuation length, expanding, skipping the terminal
step, and restarting all return the same terminal obligation.

## Interpretation

This is a formal certificate of a terminal fixed-point / non-progress
signature for the search procedure. It justifies truncating further
reparametrization of the same frontier.

It is not, by itself, an inhabitant of the unresolved Navier--Stokes endpoint
proposition. The same Lean file includes
`signature_alone_does_not_imply_arbitrary_target` to make this logical
boundary explicit.

## Promotion rule

This certificate may be promoted to GREEN only when the targeted Lean kernel
build for the source commit succeeds. It must not be used to mark the
Navier--Stokes PDE endpoint, FINAL_ROOT, or GLOBAL_EXTERNAL as proved unless
their material root is also kernel-closed with no `sorry`, `admit`, or
material `sorryAx`.
