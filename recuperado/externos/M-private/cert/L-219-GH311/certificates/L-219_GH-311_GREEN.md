# M-NS / L-219 — Forensic CI Certificate

## Historical candidate

- Historical label: `L-219`
- Historical branch: `ci/full-219`
- Historical SHA: `2b9f8a6ad6daa7b479d5f32a788a9854015744fb`
- Historical PR: `#43`
- Historical GitHub run_number: `GH-310`
- Historical RUN-ID: `34898932659`
- Historical result: `RED`
- Failure site: `MPrivate/NS/ThirdCoefficient/ActualNSBonyBridge.lean:118:18`
- Failure class: Lean algebra/proof engineering, not infrastructure
- Exact failure: direct `rw [hrootY]` could not find `(Real.sqrt d.Y)^2` because it was nested inside `(d.K * d.UL * Real.sqrt d.Y)^2`.

The historical candidate is preserved unchanged. This certificate does not rewrite or relabel that result.

## Validated fix

- Fix branch: `fix/L-219-2b9f8a6`
- Fix SHA tested: `c848a761212f8eb756c636548d6bcce5bce473f3`
- Fix PR: `#44`
- Workflow: `Lean`
- GitHub run_number: `GH-311`
- RUN-ID: `34900156098`
- Job ID: `104163917093`
- Workflow conclusion: `success`
- CI classification: `GREEN`

## Required gates

| Gate | Result |
|---|---|
| Exact candidate checkout | PASS |
| Source integrity audit | PASS |
| Install elan | PASS |
| Fetch dependencies | PASS |
| Build `MPrivate` library | PASS |
| Root import smoke test | PASS |
| Axiom dependency audit | PASS |

## Patch class

The fix changes only the algebraic closure of `projected_shell_aggregate_gives_cross_T3` by expanding the squared product before applying `hrootY`, then normalizing the resulting ring expression. No theorem statement, analytic hypothesis, or `ActualNSBonyAnalyticFrontier` field is changed.

## Canonical ledger record

```text
L-219 | historical SHA 2b9f8a6ad6daa7b479d5f32a788a9854015744fb | ci/full-219 | historical GH-310 | RUN-ID 34898932659 | RED | FIX SHA c848a761212f8eb756c636548d6bcce5bce473f3 | fix/L-219-2b9f8a6 | PR-44 | GH-311 | RUN-ID 34900156098 | job 104163917093 | BUILD PASS | SMOKE PASS | AXIOM PASS | CI GREEN
```

## Scientific-status separation

`CI GREEN` certifies that the exact fix SHA passed the defined Lean/CI gates. It does **not** by itself assert that every external or open analytic Navier–Stokes bridge has been mathematically closed. Mathematical status must be recorded separately from CI status.
