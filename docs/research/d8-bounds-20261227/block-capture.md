# Independent block capture criterion

Let V_n be nested finite-dimensional subspaces of a Hilbert space, P_n their orthogonal projections, r_n=x-P_n x, D_n=||r_n||². For any finite nonempty family of unit vectors v_j in V_m intersect V_n^perp, let B>0 be a Bessel bound: sum_j |<y,v_j>|² <= B ||y||² for every y. Since <r_n,v_j>=<(P_m-P_n)x,v_j>, we obtain
D_n-D_m >= (1/B) sum_j |<r_n,v_j>|².
Thus on increasing blocks n_k, if D_nk>0 and sum_k [sum_j |<r_nk,v_kj>|²/(B_k D_nk)] diverges, D_n tends to zero by the exact relative capture recurrence. If any D_n=0 closure already holds. No independence of individual vectors is required. B can be chosen as the largest eigenvalue of the finite Gram matrix (or the family cardinality for unit vectors).
This is a sufficient Hilbert-space criterion, not a proof of the required Baez-Duarte estimate. The divergence for the original zeta-related vectors remains open.

## Counterexample to replacing divergence by infinitely many positive captures
a_k=1/(k+2)^2, k>=0. Product through k=N-1 telescopes to (N+2)/(2(N+1)), tending to 1/2. Every capture is positive but the residual remains positive.
No Lean build, no terminal witness, no master-register decrement.