# Beal producer construction — mathematical reduction

Let a,b,c be positive, pairwise coprime, and a^x+b^y=c^z. Reduce each exponent to 4 or an odd prime as in the indexed Q10 primitive reduction.

For any odd prime l dividing abc, put A=a^x, B=b^y, C=c^z. The Frey model Y²=X(X-A)(X+B) has discriminant 16 A²B²C² and c4=16(A²+AB+B²). Pairwise coprimality implies l does not divide c4, hence the model is minimal at l and has multiplicative reduction. For an odd prime p, the divisibility of the minimal discriminant valuation at l is equivalent to p dividing e*v_l(base), where e is the exponent of the unique base divisible by l.

Define the p-defect support as primes l odd dividing abc for which p does not divide e*v_l(base). For a reduced exponent e distinct from p (including e=4), membership is equivalent to p not dividing v_l(base). If all odd valuations of that base are divisible by p, the base equals 2^k u^p for odd u, by unique factorization. At most one base is even.

Thus each mixed signature admits a dichotomy: nonempty p-defect support, or all bases whose exponents differ from p have the form 2^k u^p. This is an elementary reduction, not an exclusion. The nonempty-support case requires a genuine modular contradiction; the empty-support case requires a separate signed-power/2-adic exclusion. Neither follows from the indexed GRH Selmer length bound alone.

Indexed inputs: BealCompleto, Q10ResidualTerminal, Q10PrimitiveFamilyClosure, Q10T55SquareTransfer, BEAL_PRODUCER_SOURCES_012. The proposed producer must discharge both branches for every mixed signature and orientation. No circular use of Beal or FinalMixedExclusion is allowed.

Status: derived in prose, not Lean checked; terminal open.
