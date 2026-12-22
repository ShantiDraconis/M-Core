# Plectic Construction Interface — GREEN

Certified code SHA: `dcd97eae64053ccc9efe8f61fa79e5cd772eee88`
Frozen ref: `frozen/plectic-construction-interface-green-dcd97eae`

## Verified runs

- `a0-preaudit`: run `35177958568`, job `105063744714`, conclusion `success`.
- `certificate`: run `35177958516`, conclusion `success`.

All reported preaudit job steps completed successfully, including immutable pins, isolated Mathlib revision, A/B/C audits, and C0 metadata/open-math firewall.

## Certified scope

`a0/Plectic/ConstructionInterfaces.lean` separates:

- `PublishedPlecticPointData`
- `UniversalPlecticCycleSpec`
- `UniversalPlecticCycleWitness`
- `PublishedToUniversalBridge`

A specification does not contain its own witness. A published partial datum does not coerce to a universal witness. The bridge requires explicit proof/evidence identifiers and cannot carry `publishedPartial` as its promotion status.

## Epistemic state

This GREEN certifies the interface/type firewall only.

`PLECTIC_CONSTRUCTION` remains `openBridge`.

Binding booleans remain:

- `bsdProved = false`
- `rankBridgeProved = false`
- `leadingBridgeProved = false`
- `openMathUsedAsProof = false`

No universal plectic cycle existence theorem, height identity, non-vanishing theorem, BSD rank theorem, BSD leading-coefficient theorem, or Sha-finiteness theorem is certified by this gate.
