import ATK.PerelmanNSFieldReplay
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The homogeneous two-exponent route is obstructed. A varying geometric
coefficient instead yields an exact weighted integrability obligation.
Only scalar reduction and conditional fields are asserted. -/
noncomputable section
open MeasureTheory
namespace ATK.PerelmanNSWeightedGain
open ATK.PerelmanNSFieldReplay

theorem no_scale_invariant_energy_gain (α β : ℝ)
    (hScale : α + 3*β = 3) (hEnergy : α + 2*β ≤ 2)
    (hYoung : β < 1) : False := by linarith

theorem beta_required (α β : ℝ)
    (hScale : α + 3*β = 3) (hEnergy : α + 2*β ≤ 2) : 1 ≤ β := by
  linarith

/-- For λ=q⁴, the scaling on G is q, on y is q⁴ and on time is
q⁻⁸. The resulting measure-density product is exactly invariant. -/
theorem weighted_scaling (q G y : ℝ) (hq : q ≠ 0) :
    ((q*G)^4 * (q^4*y)) / q^8 = G^4*y := by
  field_simp
  <;> ring

def lossConstant : ℝ := 27/(32*ν^3)

theorem lossConstant_exact : lossConstant = 843750 := by
  norm_num [lossConstant, ν]

theorem lossConstant_pos : 0 < lossConstant := by rw [lossConstant_exact]; norm_num

/-- Classical estimate merely gives G proportional to the fourth-root
of enstrophy; its weighted cost is proportional to enstrophy squared. -/
theorem classical_weight_squared (C Y : ℝ) :
    (C*Y)^4*Y^4 = C^4*(Y^4)^2 := by ring

/-- Sharp Young construction, now with a genuinely varying coefficient.
The actual stretching inequality is an explicit input. -/
def depletion_of_weighted_gain (d : EnstrophyState)
    (G Y Z : ℝ → ℝ)
    (hG : ∀ t, 0 ≤ G t) (hY : ∀ t, 0 ≤ Y t) (hZ : ∀ t, 0 ≤ Z t)
    (hy : ∀ t, d.y t = (Y t)^4) (hz : ∀ t, d.z t = (Z t)^4)
    (ha : ∀ t, d.a t = lossConstant*(G t)^4*d.y t)
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t)
    (hgain : ∀ t, d.stretch t ≤ G t*(Y t)^2*(Z t)^3) :
    SignedDepletion d where
  θValue := 1/2
  hθ0 := by norm_num
  hθ1 := by norm_num
  balance := hbal
  stretching := by
    intro t
    calc
      d.stretch t ≤ G t*(Y t)^2*(Z t)^3 := hgain t
      _ ≤ (ν/2)*(Z t)^4 + (27*(G t)^4/(32*ν^3))*((Y t)^2)^4 :=
        ATK.PerelmanNSScalarYoung.half_viscosity (G t) ((Y t)^2) (Z t) ν
          (hG t) (sq_nonneg _) (hZ t) (by norm_num [ν])
      _ = (1/2)*ν*d.z t + d.a t*d.y t := by
        rw [ha, hy, hz, lossConstant]
        ring

/-- Direct reuse of the repaired historical differential consumer. -/
theorem differential_of_weighted_gain (d : EnstrophyState)
    (G Y Z : ℝ → ℝ)
    (hG : ∀ t, 0 ≤ G t) (hY : ∀ t, 0 ≤ Y t) (hZ : ∀ t, 0 ≤ Z t)
    (hy : ∀ t, d.y t = (Y t)^4) (hz : ∀ t, d.z t = (Z t)^4)
    (ha : ∀ t, d.a t = lossConstant*(G t)^4*d.y t)
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t)
    (hgain : ∀ t, d.stretch t ≤ G t*(Y t)^2*(Z t)^3) :
    ∀ t, d.yDerivative t + ν*d.z t ≤ 2*d.a t*d.y t := by
  have h := G2_differential d
    (depletion_of_weighted_gain d G Y Z hG hY hZ hy hz ha hbal hgain)
  intro t
  have hh := h t
  change d.yDerivative t + 2*(1-(1/2 : ℝ))*ν*d.z t ≤ 2*d.a t*d.y t at hh
  linarith only [hh]

/-- Exact conversion of weighted integrability into that of the actual
time coefficient. No boundedness of G is required. -/
theorem integrable_a_of_weighted (d : EnstrophyState) (G : ℝ → ℝ)
    (μ : Measure ℝ) (ha : ∀ t, d.a t = lossConstant*(G t)^4*d.y t)
    (hW : Integrable (fun t => (G t)^4*d.y t) μ) :
    Integrable d.a μ := by
  have he : d.a = fun t => lossConstant * ((G t)^4*d.y t) := by
    funext t
    rw [ha]
    ring
  rw [he]
  exact hW.const_mul lossConstant

theorem integral_a_exact (d : EnstrophyState) (G : ℝ → ℝ)
    (μ : Measure ℝ) (ha : ∀ t, d.a t = lossConstant*(G t)^4*d.y t) :
    ∫ t, d.a t ∂μ = lossConstant * ∫ t, (G t)^4*d.y t ∂μ := by
  have he : d.a = fun t => lossConstant * ((G t)^4*d.y t) := by
    funext t
    rw [ha]
    ring
  rw [he, integral_const_mul]

/-- The integrating factor proves the exact variable-coefficient Gronwall
bound, given the actual differentiability and differential inequality.
The interval concerns the smooth regime, not a continuation theorem. -/
theorem gronwall_of_signed_depletion (d : EnstrophyState)
    (h : SignedDepletion d) (T : ℝ) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt d.y (d.yDerivative t) t)
    (haCont : Continuous d.a) :
    ∀ t ∈ Set.Icc 0 T, d.y t ≤ d.y 0 * Real.exp (2 * ∫ s in 0..t, d.a s) := by
  let A : ℝ → ℝ := fun t => ∫ s in 0..t, d.a s
  let F : ℝ → ℝ := fun t => Real.exp (-2*A t) * d.y t
  have hA : ∀ t, HasDerivAt A (d.a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (haCont.intervalIntegrable _ _)
      haCont.aestronglyMeasurable.stronglyMeasurableAtFilter haCont.continuousAt
  have hF : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt F (Real.exp (-2*A t) * (d.yDerivative t - 2*d.a t*d.y t)) t := by
    intro t ht
    have hExp := ((hA t).const_mul (-2)).exp
    have hf := hExp.mul (hderiv t ht)
    convert hf using 1 <;> ring
  have hanti : AntitoneOn F (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t (interior_subset ht)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := G2_differential d h t
      have hpos : 0 ≤ 2*(1-h.θValue)*ν*d.z t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.hθ1.le))
          (by norm_num [ν])) (d.hz t)
      linarith only [hd, hpos]
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hF0 : F 0 = d.y 0 := by simp [F, A]
  have hle := hanti h0 ht ht.1
  rw [hF0] at hle
  change Real.exp (-2*A t) * d.y t ≤ d.y 0 at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (2*A t)).le
  have hcancel : Real.exp (-2*A t) * Real.exp (2*A t) = 1 := by
    rw [← Real.exp_add]
    simp [show -2*A t + 2*A t = 0 by ring]
  calc
    d.y t = (Real.exp (-2*A t) * d.y t) * Real.exp (2*A t) := by
      rw [mul_comm (Real.exp (-2*A t)) (d.y t), mul_assoc, hcancel, mul_one]
    _ ≤ d.y 0 * Real.exp (2*A t) := hmul

/-- A single weighted integral budget up to T gives one uniform enstrophy
bound throughout [0,T]. This is the downstream closure, not proof that
the weighted budget follows from the PDE. -/
theorem uniform_bound_of_weighted_budget (d : EnstrophyState)
    (h : SignedDepletion d) (G : ℝ → ℝ)
    (T M : ℝ) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt d.y (d.yDerivative t) t)
    (haCont : Continuous d.a)
    (ha : ∀ t, d.a t = lossConstant*(G t)^4*d.y t)
    (hbudget : (∫ s in 0..T, (G s)^4*d.y s) ≤ M) :
    ∀ t ∈ Set.Icc 0 T, d.y t ≤ d.y 0 * Real.exp (2*lossConstant*M) := by
  intro t ht
  have hm : (∫ s in 0..t, d.a s) ≤ ∫ s in 0..T, d.a s :=
    intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
      (Filter.Eventually.of_forall d.ha) (haCont.intervalIntegrable _ _)
  have he : d.a = fun t => lossConstant * ((G t)^4*d.y t) := by
    funext t
    rw [ha]
    ring
  have hterminal : (∫ s in 0..T, d.a s) ≤ lossConstant*M := by
    rw [he, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbudget lossConstant_pos.le
  have hexp : Real.exp (2 * ∫ s in 0..t, d.a s) ≤ Real.exp (2*lossConstant*M) :=
    Real.exp_le_exp.mpr (by linarith only [hm, hterminal])
  exact (gronwall_of_signed_depletion d h T hT hderiv haCont t ht).trans
    (mul_le_mul_of_nonneg_left hexp (d.hy 0))

/-- On the nondegenerate branch, eliminate the free coefficient G entirely:
it is the smallest nonnegative value for the absolute stretching bound. -/
def minimalGain (S Y Z : ℝ) : ℝ := |S|/(Y^2*Z^3)

theorem minimalGain_iff (S Y Z G : ℝ) (hY : 0 < Y) (hZ : 0 < Z) :
    |S| ≤ G*Y^2*Z^3 ↔ minimalGain S Y Z ≤ G := by
  unfold minimalGain
  rw [div_le_iff₀ (by positivity : 0 < Y^2*Z^3)]
  ring_nf

theorem minimalGain_weight_exact (S Y Z : ℝ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    (minimalGain S Y Z)^4 * Y^4 = S^4/(Y^4*(Z^4)^3) := by
  unfold minimalGain
  have hAbs : |S|^4 = S^4 := by
    rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, sq_abs]
    ring
  rw [div_pow, hAbs]
  field_simp
  <;> ring

/-- Degenerate branch: a finite coefficient cannot hide nonzero
stretching when the gain denominator vanishes. -/
theorem gain_zero_branch (S Y Z G : ℝ) (hden : Y^2*Z^3 = 0)
    (hgain : |S| ≤ G*Y^2*Z^3) : S = 0 := by
  rw [mul_assoc, hden, mul_zero] at hgain
  exact abs_eq_zero.mp (le_antisymm hgain (abs_nonneg _))

end ATK.PerelmanNSWeightedGain
#print axioms ATK.PerelmanNSWeightedGain.no_scale_invariant_energy_gain
#print axioms ATK.PerelmanNSWeightedGain.beta_required
#print axioms ATK.PerelmanNSWeightedGain.weighted_scaling
#print axioms ATK.PerelmanNSWeightedGain.lossConstant_exact
#print axioms ATK.PerelmanNSWeightedGain.classical_weight_squared
#print axioms ATK.PerelmanNSWeightedGain.depletion_of_weighted_gain
#print axioms ATK.PerelmanNSWeightedGain.differential_of_weighted_gain
#print axioms ATK.PerelmanNSWeightedGain.integrable_a_of_weighted
#print axioms ATK.PerelmanNSWeightedGain.integral_a_exact

#print axioms ATK.PerelmanNSWeightedGain.gronwall_of_signed_depletion

#print axioms ATK.PerelmanNSWeightedGain.uniform_bound_of_weighted_budget

#print axioms ATK.PerelmanNSWeightedGain.minimalGain_iff
#print axioms ATK.PerelmanNSWeightedGain.minimalGain_weight_exact
#print axioms ATK.PerelmanNSWeightedGain.gain_zero_branch
