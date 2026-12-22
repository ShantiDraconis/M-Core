# L-251 to L-275 certification protocol

This branch is an audit workspace only. It must not be merged into `main` as scientific content.

## Invariants

1. `L-n` is assigned only after the exact declaration, file, and first defensible historical SHA are identified.
2. Historical snapshots are frozen as `ci/full-n` and never force-moved or overwritten.
3. A failing historical snapshot remains preserved as RED.
4. A fix is created only on `FIX-L-n`, from the exact historical SHA, with the smallest proof-engineering patch needed.
5. A GREEN certificate requires all gates below to pass for the exact tested SHA.
6. CI status and mathematical status are recorded separately.

## Required CI gates

- exact candidate checkout (`git rev-parse HEAD == PR head SHA`)
- source integrity audit (`python3 audit.py`)
- elan installation
- dependency fetch (`lake update`)
- `lake build MPrivate`
- root import smoke (`lake env lean MPrivate.lean`)
- axiom dependency audit (`lake env lean MPrivate/Audit.lean`)

The canonical harness is `ci/cert-base-226-250`, whose workflow checks out `${{ github.event.pull_request.head.sha }}` and explicitly verifies the checked-out SHA.

## Certificate record

Each final record must contain:

- L number
- exact declaration name
- exact file
- historical SHA
- historical blob SHA
- immutable historical branch
- GH run number
- GitHub Actions RUN-ID
- JOB-ID
- result of every required gate
- exact error file/line/text when RED
- FIX branch/SHA/blob when applicable
- rerun IDs when applicable
- final CI status
- separate mathematical status (`PROVED`, `CONDITIONAL`, `OPEN_BRIDGE`, `EXTERNAL`, or another explicitly justified tag)

## Historical reconstruction rule

Do not infer an L number from GitHub run number, PR number, batch slot, chronological position alone, or commit ordinal on a divergent branch. The mapping must be supported by the declaration history itself.
