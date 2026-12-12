# Transverse RH closure: projection, dissipation and orthogonal obstruction

Status: mathematical reductions, not terminal proof. No new kernel run.

Let H=L²(0,∞), chi=1_(0,1], rho_k(t)=fract(1/(kt)), V_N=span(rho_1,...,rho_N), P_N its orthogonal projection, r_N=chi-P_N chi and D_N=||r_N||². For g=(I-P_N)rho_(N+1) nonzero, D_N-D_(N+1)=|<r_N,g>|²/||g||² by orthogonal decomposition; if g=0 the gain is zero. For M>N the block gain is ||P_(V_M intersect V_N^perp) r_N||². If D_N>0, relative gain alpha_N=(D_N-D_(N+1))/D_N lies in [0,1]. Divergence of sum alpha_N implies D_N→0 by 1-x≤exp(-x); a zero D_N also suffices.

Let V=closure(union V_N). P_N chi→P_V chi: approximate P_V chi by vectors in the increasing union and use the best approximation property. Thus lim D_N=||chi-P_V chi||². The condition every f orthogonal to all rho_k is orthogonal to chi is equivalent to chi∈V by the orthogonal complement theorem. It is not a weaker independent hypothesis.

## Direct arithmetic obstruction

For a hypothetical zeta zero s with 1/2<Re(s)<1, define on V_N+span(chi) the Mellin functional L_s(f)=integral f(t)t^(s-1) dt. For residual f=chi-sum c_k rho_k, on t>1 f=-S/t, S=sum c_k/k. Hence |S|≤||f||_2 and Cauchy-Schwarz on (0,1) gives |L_s(f)|≤||f||_2[(2 Re(s)-1)^(-1/2)+(1-Re(s))^(-1)]. Mellin identities give L_s(rho_k)=0 and L_s(chi)=1/s. Therefore D_N≥1/(|s|²[(2 Re(s)-1)^(-1/2)+(1-Re(s))^(-1)]²)>0 for every N. This recovers the obstruction in the historical B1 proof; it does not exclude such zeros.

## Cross-domain boundary

NS SignedGainCore is a conditional producer interface, not an unconditional estimate for RH. No YM or Hodge coercivity transfer is established. Remaining obligation: arithmetic exclusion of the orthogonal obstruction or independent divergent relative block gain. Do not infer it from monotonicity or abstract coercivity alone.

Sources: atk-kernel/ATK/BDDistSqPort.lean; conditional/RIEMANN_BRIDGE.md; ShantiDraconis/navier-stokes-critical-barrier-audit/audit/producer-first/SignedGainCore.lean.