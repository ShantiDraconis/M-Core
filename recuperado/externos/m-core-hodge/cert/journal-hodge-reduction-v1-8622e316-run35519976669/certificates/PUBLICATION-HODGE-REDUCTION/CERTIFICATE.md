# MCCS-HDG Journal Reduction Certificate V1

## Certified result

This certificate covers the formally verified **conditional reduction theorem**
implemented in `MCore.Publication.JournalReductionCertificate`.

Audited source commit:

`582b95d0cfc60b869c6e6d67223e92db8e114dc4`

GitHub Actions:

- Run: `35519884168`
- Job: `106102027969`
- Result: **SUCCESS**
- Lean: `leanprover/lean4:v4.19.0`
- Journal reduction certificate audit: **SUCCESS**
- Clean reproduction: **SUCCESS**

The CI log reports that each of the following does **not depend on any axioms**:

1. `MCore.Publication.journal_local_r1d_r2_r3_closure`
2. `MCore.Publication.journal_geometric_payload_implies_concrete_algebraicity`
3. `MCore.Publication.journal_geometric_payload_implies_hodge`

## Mathematical statement certified

For a fixed input ((X,p,\alpha)), if the following are supplied:

1. an R1d witness choosing a (overline{\mathbf Q})-defined Hodge-locus point for the transported class;
2. R2 algebraicity of that transported class in the selected fiber, expressed as membership in the concrete rational span of algebraic cycle classes;
3. the R3 specialization payload, i.e. a cycle-specialization operation compatible with the cycle-class realization and cohomological transport;

then the original class belongs to `InConcreteCycleSpan`.

Quantifying this payload over every smooth projective input yields
`ConcreteAlgebraicityPayload`.  At an explicit
`HodgeCertificationBoundary`, the already-certified K15--K26 reduction
transports that payload to `GradedRationalHodgeConjecture`.

## What this certificate does not certify

The following remain open mathematical inputs:

- R1d: existence of the required (overline{\mathbf Q}) Hodge-locus point;
- R2: algebraicity of the transported class in that fiber;
- R3: cycle-class/specialization compatibility with the required geometry;
- the unconditional rational Hodge conjecture.

Therefore:

`HODGE_PROVED=false`

`may_export_reduction_theorem=true`

`may_export_hodge_proof=false`

This certificate **must not be cited as an unconditional proof of the Hodge
conjecture**.  It may be cited as a machine-checked, axiom-free conditional
reduction/factorization result with an explicitly isolated mathematical
frontier.

## Provenance pins

- K26: `8cc6a5f004457a47e11e981cbd1852c98f2bd5c0`
- Kummer fixture: `e1d5e6a4d7a75630a4c17a141d667c1961187e7e`, run `35518910480`
- R3 reduction: `532d9ec8dbcd707bf4e3708cac7c88910126023f`, run `35519137684`
- R2 reduction: `dbea78e64e65215203be5b34357607fcc2f6deab`, run `35519288075`
- Journal theorem source: `582b95d0cfc60b869c6e6d67223e92db8e114dc4`, run `35519884168`

## Recommended article description

> We provide a Lean-checked reduction of the graded rational Hodge
> algebraicity endpoint to three explicit geometric obligations: a
> (overline{\mathbf Q})-defined Hodge-locus point, algebraicity of the
> transported fiber class, and compatibility of algebraic-cycle
> specialization with cohomological transport.  The formal reduction is
> axiom-free in the audited Lean environment.  The three geometric obligations
> remain open and no unconditional proof of the Hodge conjecture is claimed.
