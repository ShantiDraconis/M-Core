# Round 56 — odd prime power residual (Beal)

Lean 4.35 / Mathlib 56a0058. For prime p>2, positive B, p not dividing B, any equality p^N+B²=C² forces C−B=1: the product (C−B)(C+B)=p^N forces both factors to be powers of p. If the smaller is divisible by p then so is the larger, hence p divides 2B, contradiction. Thus p^N=2B+1. For positive b,c, when the exponents y,z have common divisor 2d with d≥2, B and C are positive dth powers. Distinct positive dth powers cannot differ by one. This excludes the primitive family for a=p^l (l>0) and symmetrically b=p^l. Any solution in that family must contain an actual common prime and have gcd(a,b,c)>1.

The new residual is equivalent to the previous ExclusaoResidualPowerTwo; the old original_consumer is replayed conditionally on the reduced residual. Exact older definitions and module artifacts were recovered from the historical pin cf7874ce006d5063053cd02a326479749abfa144 and archived Lean4.35 modules. The signature (3,4,4), with a=3^l and primitive b, lies outside all previous covered families, as certified by new_signature_outside.

Illustration only: with a=3^l,b=5^m (l,m≥1), exponents 3..200, finite enumeration gives 798,878 additional signatures excluded from the previously remaining 6,845,677. These are signatures, not 798,878 ledger proofs, and not estimates of the remaining global Beal problem. Count not kernel-certified; universal family exclusion is.

Five existing residual consumers have exact conditional producers or transports from the new residual. No terminal result or ledger debit. No new spend, main merge or deployment.
