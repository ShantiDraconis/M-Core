# Actual Gaussian residual witness (P-NS-001-R1)
29 December 2026. Parent 32a4b7fa, Lean 4.35, Mathlib 56a00585.

The concrete datum is no longer a free Schwartz parameter. gaussianScalarSchwartz constructs exp(-|x|²), proving all Schwartz derivative decay bounds via polynomial temperate growth of -|x|², the iterated chain-rule norm estimate, and the elementary exponential series bound. gaussianSwirl constructs the actual curl ε∇×(0,0,exp(-|x|²)); its component equality, divergence zero and nonzero character for ε≠0 are proved. Fourier conventions are those of NSEquacao.v0S, cycles per unit. Gaussian scalar Fourier transform is imported from Mathlib and evaluated, with directional Fourier transform obtained by the differentiable/integrable Fourier identity. Thus the squared complex vector norm equals exactly 4π⁵ε²(ξ₀²+ξ₁²)exp(-2π²|ξ|²), with no profile hypothesis.

gaussianSwirl_residual_nonempty exhibits ν=43/20 and ε=27/10, a genuine nonzero divergence-free Schwartz datum with all three previous exclusions (scaled-small, early safe-time, integrated spectral window) and X=243/25<πν². The direct rational bound also excludes the older band certificate. All three original moment and heat hypotheses are now filled by theorem terms from the actual datum. This proves nonemptiness of the critical-small residual class relative to the current covered classes in Lean. It does not prove the global continuation of that class in the current kernel, nor any universal terminal theorem.

## Independent analytic critical route, not yet formalized

For r=|ξ|>0 and η away from 0 and ξ, divergence-free Fourier fields give
|ξ·v(η)| ≤ |ξ| sin θ |v(η)|, θ=angle(ξ,η), by projecting ξ perpendicular to η. This applies also to complex coefficients, since the projection acts on the real direction and the Hermitian Cauchy–Schwarz inequality applies. The exact nonnegative angular Riesz integral is

I(ξ)=∫ dη/(|η|²|ξ-η|²)=π³/r,
J(ξ)=∫ cos²θ dη/(|η|²|ξ-η|²)=π³/(2r),
hence I-J=π³/(2r).

Proof: for A=|η|², B=|ξ-η|² use 1/(AB)=∫₀¹ [t A+(1-t) B]⁻² dt and 1/(A²B)=2∫₀¹ t[t A+(1-t) B]⁻³ dt. The shifted coordinate k=η-(1-t)ξ gives denominator |k|²+Δ, Δ=t(1-t)r². Direct spherical integrals at Δ>0 give ∫(|k|²+Δ)⁻²=π²/√Δ, ∫(|k|²+Δ)⁻³=π²/(4Δ^(3/2)), and ∫(k·ξ/r)²/(|k|²+Δ)³=π²/(4√Δ), by rotation symmetry. Odd mixed term vanishes (for fixed t). The remaining t-integrals are ∫₀¹ 1/√(t(1-t)) dt=π and ∫₀¹[√t/√(1-t)+√(1-t)/√t]dt=π. Nonnegative integrands justify Tonelli; the two point singularities are null sets. The formula yields the exact constant.

For actual divergence-free Fourier field v, let X=∫r|v|², Y=∫r³|v|², E=∫r²|v|², Z=∫r⁴|v|² and g=r²|v|². Cauchy–Schwarz in the convolution gives B(ξ)²≤π³/(2r)(g*g)(ξ), where B(ξ)=∫sinθ(ξ,η)|v(η)||v(ξ-η)|dη, with angle relative to the divergence-free factor; swapping η and ξ-η if required by nl. Thus ∫r B²≤(π³/2)E². For the actual nonlinear Bq, ||Bq||≤2πrB. Pairing with r v and Cauchy–Schwarz produces (1/2) X'+cY≤√2 π^(5/2)√X Y, using E≤√(XY). The sufficient strict threshold is X(0)<8ν²/π, which the actual Gaussian satisfies as the Lean arithmetic theorem gaussianSwirl_angular_threshold. No sharp fractional Sobolev estimate is required in this alternate analytic route.

For enstrophy, ∫r²B²≤π³ E Y, since |η+ζ|≤|η|+|ζ|. Pairing Bq with r² v bounds the nonlinear term by 2π^(5/2)√(Z E Y), hence E'≤(4π⁵/c)E Y, after Young. The critical barrier bounds ∫Y and Gronwall controls E on finite time intervals. The previously certified smooth-continuation mechanism can then apply if these fractional Fourier energy identities and bounds are formalized on genuine solutions. This entire angular integral and PDE-bound paragraph remains an analytical route, not a Lean-certified proof, and is not evidence for the universal NS problem.
