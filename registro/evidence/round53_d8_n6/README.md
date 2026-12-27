# Round 53: D8 genuine graph and exact N6 repair

The source pin of N6 is c91f1e44d027825b8b64cf135ab2e4f1fca1c532; the original graph source pin is atk-math-core-public 48c72c4b0b99216f0844e90d0f4a650dd9bbb5f9. Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The local five-module N6 chain passed after narrowing the tactic umbrella, adding explicit Polynomial continuity import, and repairing only the body of liftCopies_mem. The patch applies to the original SHA, preserving type and all hypotheses. The remote full build remains unverified.

D8 uses the 256 integers with 8-bit words and an edge iff XOR is a single power of two. Each nonzero word clears its least significant set bit, and strong induction proves connectivity. All edge weights equal 1. The original ATK.GapGrafo.poincare_grafo is replayed verbatim. Three general premises are legitimate local parameters, not universal mathematical assertions. D8GenericPremiseAudit proves explicit counterexamples for arbitrary graph connectivity and arbitrary edge weights. These are structural classifications, not new proofs of the seven terminal conjectures.

## Exact spectral calculation (independently verified integer arithmetic, not yet Lean)
For normalized Walsh characters e_S(v)=(-1)^{|S∩v|}/16, the ordinary unweighted graph Laplacian L has eigenvalues 2|S|. All 65,536 orthogonality inner products and 65,536 Laplacian equations were verified exactly. Constant functions are the zero mode, and the first nonzero eigenvalue is 2. Thus `<f,Lf> ≥ 2∑(f−mean)^2`; the historical ordered-pair energy is twice this. A positive constant provides a counterexample to any coercivity without mean removal or a genuine anchor, certified in Lean.

If f(0)=0, write f=Σ c_S e_S. Then Σ c_S=0. By weighted Cauchy–Schwarz, |c_empty|² ≤ (Σ_{S≠empty}1/(2|S|)) Σ_{S≠empty}2|S| c_S². Also Σ_{S≠empty}c_S² ≤ (1/2)Σ_{S≠empty}2|S|c_S². Hence <f,Lf> ≥ (1680/64093)∑ f². This analytic bound is not claimed to be a Lean theorem; the weaker anchored bound using the actual path lemma is kernel certified in D8AnchoredReplay. Neither proves convergence of real conjecture residuals without a faithful bridge.

FINAL_ROOT 0/7. No main merge, paid inference or deployment.
