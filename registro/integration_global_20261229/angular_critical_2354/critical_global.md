# Angular Fourier critical-small-data producer — genuine class discharged
29 December 2026, parent cb9e07d2; Lean 4.35.0, Mathlib 56a00585.

## Exact integral and physical coefficient
For ξ≠0, let P_perp(η)ξ=ξ−⟨ξ,η⟩η/|η|². At η=0 the exact value is ξ; we do not posit a limiting direction. For the genuine complex divergence-free Fourier factor f(η), ip(η,f(η))=0, the longitudinal component drops out exactly, and |ip(ξ,f(η))|≤|P_perp(η)ξ| |f(η)|. The proof uses the actual ATK nonlinear convolution and Leray projection.

The kernel
  R(ξ,η)=|P_perp(ξ)η|²/(|η|⁴|ξ−η|²)
has exact integral ∫R(ξ,η)dη=π³/(2|ξ|), including integrability. Proof term angularRiesz_integral uses the Feynman identity 1/(a²b)=∫₀¹2t/(ta+(1−t)b)³, square completion and translation, explicit radial primitive, positive scale, measure-preserving Householder rotations and coordinate permutations, Beta integral, and justified Fubini. No missing angular constant or assumed kernel estimate. The two zero-frequency exceptions are measured as null sets; no artificial replacement of a nonzero directional limit by an exact zero.

The actual angular Cauchy kernel integral is ∫|P_perp(ξ−η)ξ|²/(|ξ−η|²|η|²)dη=(π³/2)|ξ|. For g(η)=|η|²|f(η)|² the exact integrated bound gives nonlinear Bq:
  |Bq f(ξ)|² ≤ 2π⁵ |ξ| (g*g)(ξ).
All Cauchy estimates cover the degenerate zero-integral cases without division by a null parameter.

## Certified critical and enstrophy differential inequalities
Let X=∫|ξ||v|², Y=∫|ξ|³|v|², E=Q1=∫|ξ|²|v|², Z=Q2=∫|ξ|⁴|v|², c=4π²ν and K=√(2π⁵). The exact coefficient K is a sufficient constant, not asserted optimal. On each genuine SolF interval:
  E² ≤ X Y,
  X' ≤ -2(c-K√X)Y,
  E' ≤ -c Z + (4π⁵/c) E Y.
The derivative of the genuine moment (including n=1) is justified by dominated differentiation using existing actual SolF bounds. The angular Riesz integral, interpolation, nonlinear pairing, derivative and energy estimates are separately checked.

If X(0)<8ν²/π=c²/K², choose M=(X(0)+8ν²/π)/2 and δ=c-K√M>0. The strict boundary barrier gives X(t)≤M. Put a=(4π⁵/c)/(2δ). The actual Lyapunov function E(t)exp(aX(t)) has nonpositive derivative since the Y coefficients cancel exactly; E(t)≤E(0)exp(aX(0)) for the whole interval. No independent ∫Y bound, extra parameter hypothesis or fractional Sobolev postulate is needed. In physical Fourier normalization with multiplier 2π|ξ| the sufficient condition is ||u₀||_{Ḣ^(1/2)}<4ν. The theorem is a sufficient small-critical-data regularity result, not the general three-dimensional problem.

## Original physical consumer and strict improvement
O3_angular_critical_small uses the genuine local physical solution and original model enstrophy transport; global_angular_critical_small invokes the previously certified blowup criterion, not the unresolved universal O3. angular_critical_produces_window supplies the actual original energy-window term. In particular, gaussianSwirl_global_critical is the certified global smoothness of the specific true nonzero divergence-free Schwartz swirl with ν=43/20, ε=27/10, X=243/25<1849/(50π). This field was already certified to lie outside scaled-small, Picard-safe-time and the stronger integrated spectral-floor cover. angular_critical_strict_extension demonstrates the new class strictly enlarges those classes.

HighDataBeyondAngularCritical is the former HighDataNoIntegratedFloor with the new angular small-data class removed (a further intrinsic antecedent). no_integrated_iff_beyond_angular and O3_iff_beyond_angular_critical demonstrate the two directions and connect the original consumers. ATK.Oraculo.Folhas20261229.nsO3 now has the new residual type, with its original closedMath_real and FINAL_ROOT consumers reproduced. No change to the original classical NS target or to the other six problems. The remaining large-critical-data coverage is genuinely open. FINAL_ROOT 0/7, 563 official pending; no ledger debit for this local sufficient class.

The source is certified using Lean 4.35.0 and leanchecker on the original modules, with only propext, Classical.choice and Quot.sound. No paid build/deployment or main merge.
