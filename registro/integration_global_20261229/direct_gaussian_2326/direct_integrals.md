# P-NS-001-R1: direct integral deficit and exact moments
29 December 2026; parent 83425059. All 49 new theorems compiled in the original NSSpectralEnergyWindow module and the original Oraculo.Folhas20261229 consumer was replayed. No terminal proof/debit.

For b=s²>0, C=4π⁵ε² and f(ξ)=C(ξ₀²+ξ₁²)exp(-s²|ξ|²), let a=C/(12s²), L={f≤a}, H={2a≤f}. The total integral A=Cπ√π/s⁵≤2Cπ/s⁵. Both sets are measurable; all positive superlevels have finite measure.

Low mass: the shell 2/s≤|ξ|<9/(4s) lies in L by monotonicity of x exp(-x) on [1,+∞) and 4 exp(-4)≤1/12. Coordinate permutation symmetry gives the exact angular factor 2/3 on every radial shell. On this shell |ξ|²exp(-s²|ξ|²)≥4/(433s²), since exp(6)<(11/4)^6<433. The shell volume is (4π/3)((9/(4s))³-(2/s)³); hence the lower mass is ≥A/100 by exact rational arithmetic.

High mass: on the shell 1/s≤|ξ|<6/(5s), x=s²|ξ|² lies in [1,3/2]. Therefore x exp(-x)≥(3/2)exp(-3/2)≥6/19, using exp(3/2)≤19/4. Integrating and using the same exact angular factor yields at least C(2/3)(6/(19s²)) times shell volume. The part outside H has f≤2a; subtracting 2a times full shell volume gives a lower bound on the H integral of at least A/50. Both estimates use only direct integrals and rational constants.

For every q>0 use the superlevel B={f≥q}. If q>a, B is disjoint from L. If q≤a, the indicator q1_B plus half of f1_H is pointwise ≤f. Thus q vol(B)≤A-min(E_L,E_H/2). Supremum over the nonempty positive thresholds, bounded above, proves Hstar≤99 A/100. No incomplete Gamma, no undefined 0/0, no arbitrary tolerance, no assumed lower mass.

The moment calculation from the actual density gives, for k∈ℕ, M_k(ε,b)=(16π⁶ε²/3)b^(-(k+5)/2)Γ((k+5)/2), by radial integration and measure-preserving coordinate permutations. Here k is the power of |ξ| (Q_j=M_{2j}). At b=2π²: M₀²=π³ε⁴/2, M₁=4ε²/3, M₀M₂=5πε⁴/8. For heat b=2π²+8π²νt one obtains M₀²=π³ε⁴/[2(1+4νt)^5]. Gamma in this moment evaluation is the complete ordinary Gamma, not an incomplete Gamma tail. All concrete evaluations above are certified.

The previous three analytic moment/heat premises have been replaced in the producer by a single pointwise identity ||v0S S ξ||²=f(ξ) for ν=43/20, ε=27/10. Separate theorem gaussian_profile_no_band_rational proves direct exclusion of the older spectral-band certificate from the same identity, using the exact rational deficit. The existing stronger integrated-floor exclusion remains intact. This does not construct the actual Schwartz Fourier transform of the physical swirl or prove critical global regularity in Lean; those are outstanding. No universal NS closure.
