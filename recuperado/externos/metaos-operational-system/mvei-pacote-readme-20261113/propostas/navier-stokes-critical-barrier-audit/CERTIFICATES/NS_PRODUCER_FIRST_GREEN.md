# NS Producer-First GREEN Certificate

Status: **GREEN (producer-first formal/audit layer)**

This certificate records a successful GitHub Actions execution of the Navier-Stokes
Producer-First package. It does **not** claim unconditional 3D Navier-Stokes regularity.

## Provenance

- Repository: `ShantiDraconis/navier-stokes-critical-barrier-audit`
- Tested commit: `a4e947804c2d111fcd1665a04b1b1655d8eb25b7`
- ProducerFirst.lean blob after fix: `13d572bd6d074d76bc98240bbff259568eda0a4c`
- Workflow: `NS producer-first certificate`
- Run ID: `36344298570`
- Conclusion: **SUCCESS**
- Artifact ID: `10939767591`
- Artifact digest: `sha256:e737e9925dc1a9994a9776c0b9ac70b85d681dadb04226aff319163e52981f7b`

## Certified checks

- Producer-first fail-closed protocol: **GREEN**
- Lean 4 / Mathlib dependency resolution: **GREEN**
- `ProducerFirst.lean` kernel compile: **GREEN**
- Proof-escape scan (`sorry`, `axiom`, `admit`, `sorryAx`): **GREEN**
- Run-bound certificate generation: **GREEN**
- Artifact upload: **GREEN**

## Exact mathematical boundary

Constructed and checked:

```text
a(t) := C * y(t)
SignedGainCertificate -> FlexibleStretchingBound
C * totalY <= C * E0/(2*nu)
standard unsigned residual = C*y^3
energy-compatible residual = C*y^2
```

Terminal OPEN_MATH remains:

```text
ActualNS_to_SignedGainCertificate
```

i.e. derive from genuine 3D Navier-Stokes dynamics

```text
stretch(t) <= theta*nu*z(t) + C*y(t)^2
0 <= theta < 1
C >= 0
```

without circularity, hidden oracle, scalar-blind signed-flux inference, or
forbidden derivative loss.

## Promotion status

```text
PRODUCER_FIRST_LAYER = GREEN
TERMINAL_OPEN_MATH = OPEN
FINAL_PROOF = FALSE
FINAL_ROOT = null
```

The repository-wide `audit-integrity` workflow is tracked separately; its
legacy G1C capture gate was already RED on earlier commits and is not used to
promote this producer-first certificate.
