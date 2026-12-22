# Hodge Terminal Wheel Certificate v1

Status: **GREEN / CERTIFIED_FORMALIZATION**

Kernel-certified theorem:

`MCore.BackwardAudit.hodge_terminal_cycle`

Certified cycle:

```
Endpoint ↔ Gap ↔ Habitant ↔ Inhabitant ↔ Endpoint
```

Evidence:
- SHA: `c73917b9195cc20aeebe1281673de1a60390d7fd`
- CI run: `37505412296` — SUCCESS
- no new mathematical parameters
- no reopening of frozen reductions
- zero `sorry`, zero `admit`, no theorem-carrying custom axiom

Exact endpoint: `ConcreteAlgebraicityPayload`.

## Scientific boundary

This certificate establishes the complete terminal equivalence wheel and its normal-form behavior.

A separate fail-closed gate tests the stronger claim that the existence of the wheel itself produces an inhabitant of the endpoint:

`MCore.BackwardAudit.terminal_cycle_does_not_imply_endpoint`

Countermodel gate:
- SHA: `6072e43affd4db2a3f444b56c8e8192c9a1c658c`
- run: `37505589565`
- status: PENDING

The general Hodge conjecture must not be claimed proved unless that stronger inhabitance issue is resolved in the direction required by the endpoint.
