# Navier--Stokes MATERIAL_PRODUCER_GATE v1

The repository already distinguishes conditional composition from the missing
PDE analysis.

`conditional_G1_closure` receives both:

- `DynamicCoherenceBridge ActualNS`
- `KernelToDepletionBridge ν d`

and therefore does not construct either bridge from Navier--Stokes dynamics.

## Stable hole

Construct, from genuine `ActualNS` data and standard analytic objects, the
critical coherence / signed-depletion mechanism with a strict uniform budget
below one, without receiving the bridge or depletion estimate as a field.

Equivalent current frontier descriptions in the repository include:

```
ActualNS -> KernelWeightedCoherence        OPEN
KernelWeightedCoherence -> GeometricDepletion OPEN
ActualNS -> signed depletion               OPEN_BRIDGE
combined absorption budget < 1             OPEN
```

AUDIT_STATUS = GREEN
MATERIAL_STATUS = OPEN_MATH
MATERIAL_GREEN = false
