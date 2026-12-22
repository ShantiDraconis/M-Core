# NS Producer-First Signed-Gain Frontier

Status: GREEN_FROZEN
Scope: exact producer frontier; not a Navier-Stokes solution.

- Source SHA: `e21788892c0d3aafa360ac05efcd5e07540ad0a1`
- Frozen branch: `frozen/producer-first-signed-gain-nontrivial-green-e2178889`
- Producer-first CI run: `36493331005`
- Conclusion: `SUCCESS`

Kernel-checked target:

```lean
ActualNSToSignedGain State ActualNS ν data
```

where each actual solution must produce a `SignedGainCertificate` satisfying

```text
stretch(t) <= theta * nu * z(t) + C * y(t)^2
0 <= theta < 1
C >= 0
```

The same compiled module proves a nontriviality firewall:
`SignedGainCertificate` is not inhabited for arbitrary `EnstrophyData`.

This certificate does NOT construct `ActualNSToSignedGain`.
The remaining OPEN_MATH is the signed PDE estimate from genuine Navier-Stokes dynamics.
