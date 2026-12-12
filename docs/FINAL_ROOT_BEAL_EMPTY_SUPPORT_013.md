# Empty p-defect support: Fermat reduction

Assume the primitive reduced signature and empty odd p-defect support of construction 012. For each base b_i with exponent e_i distinct from p, write b_i=2^{k_i}u_i^p with u_i odd. If e_i=p, retain b_i^p. Pairwise coprimality implies at most one even base.

If every even base either has exponent p or has p dividing its 2-adic valuation, every term b_i^{e_i} is a p-th power. Fermat excludes the resulting positive solution. This includes the all-odd case.

Otherwise exactly one even base has e_i != p and p does not divide k_i. Write e_i*k_i=p*m+r with 1<=r<p. Its term is 2^r(2^m*u_i^{e_i})^p. The other terms are p-th powers. The residual equation is X^p+Y^p=2^r Z^p or 2^r X^p+Y^p=Z^p, with positive pairwise coprime variables, the two unweighted variables odd. No universal exclusion is asserted for these weighted equations. For r=1 the first orientation is related to the classical Darmon–Merel theorem, subject to its exact hypotheses and exceptional solutions; it is not used here as a certified discharge.

This closes the empty-support subcase with no exceptional 2-adic valuation using published FLT. The nonempty-support case and weighted residual remain open. Prose proof, no new Lean build.