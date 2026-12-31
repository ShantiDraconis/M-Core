# P-NS-001-R1 — Gaussian test against the exact current residual

29 December 2026. Source basis: current native M-Core Fourier equation, not the scalar model.
This is an analytical derivation, with a separately identified Lean consumer. It is NOT a
kernel-verified proof of the Gaussian transform, the fractional Sobolev inequality, or universal NS.

## 1. Fourier convention and the exact critical constant

The kernel uses the transform with e^{-2πi x·ξ}, so the physical homogeneous norm uses
Λ=(-Δ)^(1/2), with multiplier 2π|ξ|. Set X=∫|ξ||v|² and Y=∫|ξ|³|v|².
Then X_phys=2π X, Y_phys=(2π)^3 Y, and c=4π²ν.

For classical Schwartz fields use the sharp fractional Sobolev inequality
||f||_3 ≤ S_{3,1/2} ||Λ^(1/2) f||_2, where S_{3,1/2}²=2^(-1/3)π^(-2/3).
Primary literature: Sharp Sobolev type inequalities for higher fractional derivatives,
DOI 10.1016/S1631-073X(02)02576-1, and On the sharp constant in the Bianchi–Egnell
stability inequality, DOI 10.1112/blms.12837, equation (1.2). Norm conventions must
be kept as above. Vector and tensor versions follow by the triangle inequality
in L^(p/2) on sums of squared component norms.

Hölder and the three Sobolev estimates give
|< (u·∇)u, Λu >| ≤ S_{3,1/2}³ ||u||_{Ḣ^(1/2)} ||u||_{Ḣ^(3/2)}².
Thus K=1/(√2 π) is sufficient, not asserted optimal for the convective term.
In cycles-per-unit variables:
(1/2) X' + (c-4π^(3/2)√X)Y ≤ 0.
The strict small-data threshold is X(0)<πν², equivalently
||u₀||_{Ḣ^(1/2)}<√2 πν. A first-crossing argument preserves X≤X(0) and
the initial strictly positive dissipative margin. Integration bounds ∫Y.

For classical smooth solutions, let E=||∇u||²₂, Z=||Δu||²₂. The enstrophy
estimate by Hölder (6,3,2) and Sobolev is
(1/2)E' + ν Z ≤ S_{3,1} S_{3,1/2} √E √Y_phys √Z
≤ (ν/2)Z + (S_{3,1} S_{3,1/2})² E Y_phys/(2ν).
Therefore E'≤((S_{3,1} S_{3,1/2})²/ν)E Y_phys. The integrability of Y_phys and
Gronwall bound E on finite intervals; the ordinary smooth local continuation
criterion yields global regularity for this small-data class. This does not
assert a formal Lean production of the fractional estimates.

## 2. Concrete Gaussian on the current Fourier model

Use the user-selected exact rationals ν=43/20 and ε=27/10. Put
φ=e^{-|x|²}, uε=ε curl(0,0,φ)=2εφ(-y,x,0).
It is nonzero, divergence free and Schwartz (polynomial times Gaussian).
The elementary Gaussian Fourier transform in the kernel convention gives
v₀(ξ)=2πi ε(ξ_y,-ξ_x,0) π^(3/2) e^{-π²|ξ|²}.
Thus ||v₀(ξ)||²=4π^5 ε²(ξ_x²+ξ_y²)e^{-2π²|ξ|²}.
Angular integration gives ∫_{S²} sin²θ dΩ=8π/3. The radial integral is
∫_0^∞ r^k e^{-αr²}dr=Γ((k+1)/2)/(2 α^((k+1)/2)).
In particular:
X₀=(4/3)ε²; X_phys,0=(8π/3)ε²,
A₀=Q₀(v₀)=π^(3/2)ε²/√2,
Q₁(v₀)=5A₀/(4π²),
A₀²=π³ ε⁴/2,
A₀Q₁(v₀)=5π ε⁴/8.

The heat-only energy in the actual certificate is
L_heat(t)=∫ (hk(c,ξ,t)||v₀(ξ)||)² dξ
=A₀(1+4νt)^(-5/2).
Consequently its exact square, not a numerical surrogate, equals
A₀²/(1+4νt)^5.

At the given rational inputs the critical test is
(4/3)(27/10)²=243/25 < π(43/20)²,
verified as theorem gaussian_critical_numeric. This uses the 2π conversion;
do not compare the physical norm with an unconverted Fourier constant.

## 3. Exclusion from the current covered classes C

The current native residual excludes zero, ScaledSmallData, safeTime≤T₀,
and the spectral certificate (now the stronger PicardIntegratedCertificate).

The Gaussian is nonzero. The Lean theorem Ione_ge_pi gives I₁≥π by integrating
lower bounds on nested balls; no assumption of a numerically determined I₁
is needed. The exact arithmetic theorem gaussian_margin_numeric_native proves
4c κ(c)² < 10ν A₀², equivalently κ(c)² < (1/2)A₀Q₁(v₀) when the Gaussian
moments above hold. Here κ(c)=c²/((337/12)π²(I₁+1)).
The scaled-small class requires A₀Q₁(v₀)<κ_legacy²≤κ(c)², impossible.

The kernel's T₀=c/(256π(K₄+1) Rad(M₀))² satisfies
T₀≤ν/16384, by picard_time_upper. For 0≤t≤T₀,
1+4νt ≤ 1+ν²/4096 < 101/100, whose fifth power is <2.
Put x=4νt. Using (1+x)^5≥1+5x and (1+x)^5≤2:
A₀² - L_heat(t)² = A₀²[(1+x)^5-1]/(1+x)^5 ≥ 10ν A₀² t
≥ 4cκ(c)²t.
So the required strict spectral window inequality fails for every such
time, even for the stronger canonical integrated floor L(t), because
integrated_floor_le_heat_energy proves 0≤L(t)≤L_heat(t) (a bound on the floor,
NOT on the nonlinear solution). At t=T₀ the heat energy remains positive;
therefore 4cκ²T₀ < A₀², i.e. T₀ < safeTime. No safe-time reaching certificate.

Thus the specific classical Gaussian is outside all four currently covered
classes, including the integrated-floor certificate, while lying in the
classical critical small-data regime. This proves analytical nonvacuity
relative to the explicit current C, not merely existence of small data.
If C is later enlarged, repeat the exact membership test rather than
assuming disjointness.

## 4. Precise formal boundary

gaussian_formula_excludes_current_cover is compiled and leanchecker-approved.
Its hypotheses are explicit, independent Gaussian moment and heat-profile
identities:
- Q₀(v0S S)^2 = π³/2·(27/10)^4;
- Q₀(v0S S) Q₁(v0S S) = 5π/8·(27/10)^4;
- for t≥0, linearHeatEnergy(dadoNS 43/20 hν S,t)^2
  = [π³/2·(27/10)^4]/(1+4(43/20)t)^5.
It supplies all three nonzero-class exclusions without presupposing the desired
conclusion. The analytic derivation above proves the identities classically;
the genuine Gaussian Schwartz/curl transform and norms still need direct Lean
formalization, as does the sharp critical Sobolev estimate and actual critical
continuation. No claim of formal R1 coverage or terminal acceptance.
