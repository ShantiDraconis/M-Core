# NS SIGNED-GAIN CORE — GREEN FROZEN

Status: **GREEN_FROZEN_REDUCTION**
Scientific status: **OPEN_MATH**

Frozen source:
- SHA: `df808543535d34d4e8c46096b3455d76b0151fa2`
- Branch: `frozen/ns-signed-gain-core-green-df808543`
- Producer-first run: `36496747228` — SUCCESS

## Kernelized compression

For nonnegative viscosity, the canonical full certificate

```text
SignedGainCertificate ν d
```

is inhabited iff the smaller core

```text
SignedGainCore ν d
```

is inhabited, where the core keeps only:

```text
theta < 1
stretch(t) <= theta * nu * z(t) + C * y(t)^2
```

The side conditions `0 <= theta` and `0 <= C` are reconstructed by

```text
theta' = max theta 0
C'     = max C 0
```

without weakening the inequality when `0 <= nu`.

Certified theorems/definitions:
- `SignedGainCore.toCertificate`
- `SignedGainCertificate.toCore`
- `nonempty_signedGainCertificate_iff_core`
- `ActualNSToSignedGainCore`
- `actualNSToSignedGain_of_core`

The previously certified `ProducerFirst.lean` source was not modified; CI
kernel-checks the extension by concatenating it after the frozen source.

## Remaining OPEN_MATH

Construct, from genuine Navier--Stokes dynamics,

```text
ActualNSToSignedGainCore State ActualNS nu data
```

with the same flow-derived `EnstrophyData`.

This certificate does not construct that map and does not prove Navier--Stokes.
