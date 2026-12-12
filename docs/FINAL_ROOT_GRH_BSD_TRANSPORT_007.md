# GRH–BSD transport: finite-length criterion

Source: ShantiDraconis/grh-lean/grh/src/Lib/Cyclotomic/OddSha.lean, New.exists_length_shaOdd_le.

Independent auxiliary lemma: let A be an l-primary torsion Z_l-module. If length_Z_l A[l^n] <= B for every n, then A is finite and length A <= B. Proof: A[l^n] is an increasing chain; its integer lengths are nondecreasing and bounded, hence eventually constant. Equal finite lengths under inclusion imply equality by additivity of length. Since A is the union of these submodules, A equals the stable term, of cardinality at most l^B.

Conditional transport: for an elliptic curve E/Q, suppose for every prime l there is a fixed coefficient DVR O_l with finite residue field and compatible injections of Sha(E)[l^n] into the underlying additive groups of the external shaOdd modules, whose lengths are bounded by v_O_l(X) for a single nonzero integer X independent of l,n. Then each l-primary part is finite (bounded cardinalities imply stabilization), and is zero for l not dividing X. Thus Sha(E) is finite. This is not BSD: the injections and applicability of the external CM theorem are unproved; rank equality and leading coefficient remain separate obligations. No kernel verification performed.

Beal: the external ribet_columns estimate is an upper bound, not a contradiction. A Frey representation satisfying every input condition and a strictly incompatible lower bound are required. Neither is established here.

Status: auxiliary proof in prose; transport conditional; no terminal certificate.