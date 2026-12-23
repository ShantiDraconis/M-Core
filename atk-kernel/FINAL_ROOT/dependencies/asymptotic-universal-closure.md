# Asymptotic closure calculus — independent frontier
For t>1 define Z_a=t^(-a), I_a=t^a (a>0). These are functions, not arithmetic on literal infinity.
O_p O_q=O_(p+q), O_p/O_q=O_(p-q), O_p^r=O_(pr), O_p O_-p=1.
Z_a/I_b=Z_(a+b); I_a/Z_b=I_(a+b); I_a/I_b=t^(a-b); Z_a/Z_b=Z_a I_b=t^(b-a).
I_a^Z_b=exp(a log(t)/t^b)->1; Z_a^I_b=exp(-a t^b log(t))->0; I_a^I_b=exp(a t^b log(t))->infinity; Z_a^Z_b->1.
sqrt(I_a)=I_(a/2); I_a I_b=I_(a+b); Gamma(t^a+1)~sqrt(2 pi t^a) exp(a t^a log(t)-t^a).
Derivatives: (t^p)'=p t^(p-1); (I_a^Z_b)'=a x t^(-b-1)(1-b log t); (Z_a^I_b)'=-a x t^(b-1)(1+b log t); Gamma derivative=a t^(a-1) Gamma(t^a+1) psi(t^a+1).
For differentiable D, t d[D(t^p)]/dt=p t^p D'(t^p). dx=0 is not equivalent to x'->0.
For any nonnegative antitone D on naturals and cofinal increasing N_k, D(N_k)->inf D. For positive d_k=D(N_k), alpha_k=1-d_(k+1)/d_k. Product d_m=d_0 prod(1-alpha_k); sum(d_k-d_(k+1))=d_0-d_m. If d_k>=L>0 then sum alpha_k <=(d_0-d_m)/L. Conversely summable alpha implies positive product by -log(1-alpha)<=2 alpha eventually. Thus divergence iff inf D=0; finite zero handled separately.
Exact unconditional inhabitants of auxiliary models: D_n=1/(n+1), N_k=2^k-1, d_k=2^-k, alpha_k=1/2, inf D=0. Countermodel D_n=1/2+1/(2(n+1)), same indices, d_k=(1+2^-k)/2, alpha_k=1/(2(2^k+1)), inf D=1/2. Both satisfy monotonicity and cofinality. Hence no change of scale alone proves terminal zero.
## Actual obligations (docs/FINAL_ROOT_RESIDUAL_WORK_QUEUE.json)
rh: concrete relative capture divergence, not established.
beal: normalize A^p/C^r+B^q/C^r=1; primitive exclusion needs arithmetic.
nsB3: preserve historical bridge; nsO3: E'<=2sE gives E exp(-2 integral s)<=E(0); uniform strain primitive open.
pnp: n^p/2^n->0 does not prove SAT lower bound.
modularidade: faithful modularity bridge; mordellWeil: preserve historical bridge.
bsdB6: faithful low-rank bridge; bsdO6: order of vanishing equals algebraic rank, open; bsdO7: extract leading coefficient L^(m)(1)/m!, arithmetic identity open.
hodgeB5: faithful known cases; hodgeO5: nested orthogonal projections give D_N-D_M=||P_M v-P_N v||^2; rational cycle representation open.
ymB7: reconstruction; ymO8: C(t)<=K exp(-mu t) gives liminf -log C(t)/t>=mu; construction and uniform spectral gap open.
Status: analytic auxiliary proofs, no kernel run, no new terminal witness, no main merge or deployment. Previous reported Python test count not independently reproduced here.
