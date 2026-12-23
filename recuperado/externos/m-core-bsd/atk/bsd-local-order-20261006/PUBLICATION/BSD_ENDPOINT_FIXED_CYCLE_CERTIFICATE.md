# BSD Endpoint Fixed-Cycle Certificate

Branch: `atk/bsd-local-order-20261006`

HEAD: `2af68e398ac87c0d2f22b63d7264bb4beffa4030`

## Claim certified by this package

The formalization does not introduce any new mathematical parameter below
`FINAL_ROOT`. It proves that expanding the terminal root exposes the exact same
scientific endpoint and folding that endpoint returns to the same terminal root.

Lean theorems:

```lean
P06.BSD.finalRoot_eq_mathematicalEndpoint
P06.BSD.mathematicalEndpoint_eq_finalRoot
P06.BSD.finalRoot_endpoint_cycle
P06.BSD.endpoint_normalization_idempotent
```

Source:

`lean/P06/BSD/EndpointBehavior.lean`

The endpoint is

```lean
P06.BSD.ScientificEndpoint G refined
```

which is definitionally the conjunction of the two terminal scientific leaves:

```lean
P06.BSD.UniversalRealizedRankEquality G
P06.BSD.UniversalRefinedBSDIdentity refined
```

## Behavioral signature

```text
FINAL_ROOT
  -> MATHEMATICAL_ENDPOINT
  -> FINAL_ROOT
```

Repeating the normalization does not produce a third structural obligation.

## No-new-parameter rule

This package intentionally introduces no additional residual decomposition,
subdomain, rank wrapper, forcing oracle, hypothesis wrapper, or OPEN_MATH import
below FINAL_ROOT.

## Kernel gates for this exact HEAD

- repository certificate: run 37502781691
- FINAL_ROOT: run 37502781799
- local analytic-order probe: run 37502781695
- CLOSED_MATH: run 37502781762

Status at creation: IN_PROGRESS.

## Scope

This certificate proves the fixed-cycle/terminal-normal-form behavior of the
formalization. It does not replace the two scientific endpoint propositions by
an axiom, sorry, admit, or hidden assumption.
