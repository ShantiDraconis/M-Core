# Minimal-gate certification ledger

Design objective: minimum number of epistemic gates, maximum theorem density inside each gate.

Certified source SHA: `b8b1da782366a581fccd1118c389a2e191b67f0b`
Certification run: `35310277736`
Status: `GREEN_FROZEN`

## Internal I-Mathematics gates

| Gate | Scope | Certificates | Status |
|---|---|---:|---|
| G1 FOUNDATION | carrier, three states, canonical I, embeddings | C01-C05 | GREEN_FROZEN |
| G2 ARITHMETIC/ALGEBRA | explicit division, provenance, collapse, algebraic counterexample | C06-C09 | GREEN_FROZEN |
| G3 INFORMATION/ANALYSIS | refinement and contextual zero-over-zero germs | C10-C14 | GREEN_FROZEN |
| G4 GEOMETRY/CLASSIFICATION | dimension-generic coordinates and current structural classification | C15 | GREEN_FROZEN |

No extra gate is created merely because a file or lemma exists. New theorems normally densify
one of G1-G4 rather than introducing a new epistemic boundary.

## External problem gate

Each external problem receives exactly one first real bridge gate from the closed I-core into
that problem's independently defined mathematical frontier.

For Navier-Stokes:

`G5_NS = exact independently proved bridge from actual NS hypotheses to the first non-wiring NS frontier`.

Status: `OPEN`.

No structure field, proposition wrapper, assumed implication, documentation statement, or external
claim counts as closure. Downstream classical wiring is catalogued with exact references and
six-dimensional hypothesis matching; it does not multiply the number of real research gates.

## Minimal count

For the first Navier-Stokes application there are therefore **5 real gates total**:

- 4 reusable I-Mathematics internal gates;
- 1 Navier-Stokes-specific bridge gate.

For another problem, G1-G4 are reused at the same frozen SHA and only one new problem-specific
first bridge is introduced unless dense audit proves that more than one independent mathematical
frontier genuinely exists.

## Status vocabulary

- `DEFINITION`
- `PROVED_LEAN`
- `REFUTED_LEAN`
- `EXTERNAL_CLASSICAL_EXACT`
- `OPEN`
- `SOURCE_CATALOG_ONLY`
- `RED_BUILD`
- `GREEN_FROZEN`
