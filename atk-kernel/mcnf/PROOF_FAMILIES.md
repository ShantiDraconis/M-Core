# Proved / NotProved — typed evidence families

The original 14-coordinate audit vector is preserved. Its 0/1/2 values represent
recorded satisfaction, not mathematical truth, probabilities or proof terms.
There are 3^14 = 4782969 vectors; exactly one is all 2. The seven math coordinates
can be all 2 in 3^7 = 2187 vectors. The distance polynomial is (1+x+x²)^14.
The histogram and all nine coordinate operations are in proof_families.json.

The two gap components are sums of 2-v over their respective seven coordinates.
Each ranges from 0 to 14. Their sum ranges from 0 to 28. The vector (0,2) and
(1,1) on two coordinates have identical gap 2 but different meanings.

The meet is allowed as an audit aggregation when all dependencies are required.
Pointwise max is only an envelope, never a certificate: two incomplete proof
records with different missing requirements can have an all-2 envelope.
Alternative routes must be evaluated separately; accept a single complete
proof of the same exact target. No mixing of incompatible artifacts.

ProofRecord P has four constructors: missing/unknown (with cause), conditional
(Q and Q→P), proved (term P), refuted (term ¬P). A conditional bridge cannot
produce P without evidence Q. A proof and refutation of the same P cannot
coexist consistently. NotCertified(v) is the complement of the audit predicate,
not ¬P and not a proof of nonderivability in the theory.

PositiveCertificate P carries a term of P, a vector and proof that it is complete.
NegativeCertificate P carries a term of ¬P with its own audit vector.
These types do not attest external provenance by themselves. A real auditor
must bind proof, theorem type, source hash, toolchain, dependency hashes and
review decisions to one artifact. Source declarations and stale TSVs are not
fresh certification. No terminal gate or legacy output is promoted by this
change. The generator adds a separate conservative family observation field.

Proof source: ProvadoClasse.lean. Kernel compilation pending. To test:
cd atk-kernel && lake env lean mcnf/ProvadoClasse.lean
To regenerate audit observations: python3 -I mcnf/gerar_registro.py

Registry: 42 coordinate expressions (14 × 3) and 24 semantic extensions.
Each registry row defines the scope and recovery condition; not all semantic
aliases are implemented as separate Lean constructors. No occurrence frequency
of new aliases is claimed.
