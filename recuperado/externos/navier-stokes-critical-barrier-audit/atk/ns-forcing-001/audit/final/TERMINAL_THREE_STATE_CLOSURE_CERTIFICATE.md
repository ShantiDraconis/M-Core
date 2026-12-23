# NS Terminal Three-State Closure Certificate

Status: SOURCE_READY / BUILD_PENDING

Branch: `atk/ns-forcing-001`
Formal source: `open_math/ActualNSToSignedGainCore/P04TerminalThreeStateClosure.lean`
Source commit: `5d3cd584f27f5e1ca8da6b342692698f6e008289`
Kernel-gate commit: `94395904f79f741684fb65a147748041ba380ffd`

## Certified structural claim

A finite three-state terminal closure is formalized with codes 0, 1, 2:

- left = 0
- core = 1
- right = 2

The closure map satisfies:

- left -> core
- right -> core
- core -> core
- closure is idempotent
- left and right meet at the same core
- mixed last-bit code `0/1` normalizes to `1/1`
- mixed last-bit code `0/2` normalizes to `2/2`
- normalization is idempotent
- the fixed points are exactly the diagonal codes `i/i`

This formalizes the bilateral-collapse / middle-fixed-point structure of the
terminal search frontier without adding a new Navier--Stokes PDE parameter.

## Logical boundary

The module also proves a negative control showing that the abstract closure
structure does not create an arbitrary endpoint proposition. Therefore this
certificate establishes the terminal closure invariant, not by itself the
material Navier--Stokes regularity endpoint.

## Promotion

Promote this certificate to GREEN only after the targeted Lean kernel build
succeeds for the kernel-gate commit.
