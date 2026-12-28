import ATK.NSSpectralResidual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Counterexample to sufficiency of scalar energy, enstrophy, dispersion,
and the unit-constant monomial bound. This is not a solution of the NSE. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace ATK.NSScalarEnergyCounterexample

def y (t : ℝ) : ℝ := 2 / Real.sqrt (1-t)
def E (t : ℝ) : ℝ := 4 + 8 * Real.sqrt (1-t)
def z (t : ℝ) : ℝ := (81/256) * y t ^ 3
def S (t : ℝ) : ℝ := (97/256) * y t ^ 3
def g (t : ℝ) : ℝ := (S t-z t)/y t
def aStar (t : ℝ) : ℝ := max 0 (S t-(z t-y t^2/E t))/y t

theorem root_pos (t : ℝ) (ht : t < 1) : 0 < Real.sqrt (1-t) :=
  Real.sqrt_pos.2 (sub_pos.mpr ht)

theorem y_pos (t : ℝ) (ht : t < 1) : 0 < y t :=
  div_pos (by norm_num) (root_pos t ht)

theorem E_ge_four (t : ℝ) : 4 ≤ E t := by
  unfold E
  linarith [Real.sqrt_nonneg (1-t)]

theorem y_ge_two (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : 2 ≤ y t := by
  have h := Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith)
  rw [Real.sqrt_one] at h
  unfold y
  apply (le_div_iff₀ (root_pos t h1)).2
  linarith

theorem scalar_energy_identity (t : ℝ) (ht : t < 1) :
    HasDerivAt E (-2*y t) t := by
  have hs := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).sqrt
    (sub_ne_zero.mpr ht.ne')
  change HasDerivAt (fun x : ℝ => Real.sqrt (1-x)) ((0-1)/(2*Real.sqrt (1-t))) t at hs
  convert (hs.const_mul 8).const_add 4 using 1
  · unfold E
    rfl
  · unfold y
    field_simp [(root_pos t ht).ne']
    <;> ring

theorem scalar_enstrophy_identity (t : ℝ) (ht : t < 1) :
    HasDerivAt y (2*(S t-z t)) t := by
  have hs := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).sqrt
    (sub_ne_zero.mpr ht.ne')
  change HasDerivAt (fun x : ℝ => Real.sqrt (1-x)) ((0-1)/(2*Real.sqrt (1-t))) t at hs
  have hh := (hasDerivAt_const t (2:ℝ)).div hs (root_pos t ht).ne'
  convert hh using 1
  · unfold y
    rfl
  · unfold S z y
    field_simp [(root_pos t ht).ne']
    <;> ring

theorem scalar_dispersion_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    y t ^ 2 ≤ E t * z t := by
  have hy := y_ge_two t h0 h1
  have hE := E_ge_four t
  have hz : 0 ≤ z t := by unfold z; positivity
  have hcoef : 1 ≤ 4*(81/256:ℝ)*y t := by linarith
  calc
    y t^2 = 1*y t^2 := by ring
    _ ≤ (4*(81/256:ℝ)*y t)*y t^2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = 4*z t := by unfold z; ring
    _ ≤ E t*z t := mul_le_mul_of_nonneg_right hE hz

theorem scalar_sobolev_bound (t : ℝ) :
    S t ^ 4 ≤ y t ^ 3 * z t ^ 3 := by
  have h : (97/256:ℝ)^4 ≤ (81/256:ℝ)^3 := by norm_num
  calc
    S t ^ 4 = (97/256:ℝ)^4 * y t^12 := by unfold S; ring
    _ ≤ (81/256:ℝ)^3 * y t^12 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = y t^3 * z t^3 := by unfold z; ring

theorem scalar_enstrophy_unbounded (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ B < y t := by
  let b : ℝ := max B 0 + 1
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right B 0]
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [le_max_right B 0]
  have hBi : B < b := by dsimp [b]; linarith [le_max_left B 0]
  have hi : 0 < b⁻¹ := inv_pos.mpr hb
  have hi1 : b⁻¹ ≤ 1 := by exact inv_le_one_of_one_le₀ hb1
  let t : ℝ := 1-(b⁻¹)^2
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith [mul_nonneg hi.le (sub_nonneg.mpr hi1)]
  have ht1 : t < 1 := by dsimp [t]; nlinarith [sq_pos_of_pos hi]
  have hs : Real.sqrt (1-t) = b⁻¹ := by
    rw [show 1-t = (b⁻¹)^2 by dsimp [t]; ring, Real.sqrt_sq hi.le]
  refine ⟨t,ht0,ht1,?_⟩
  unfold y
  rw [hs, div_inv_eq_mul]
  linarith

theorem scalar_dissipative_identity (t : ℝ) (ht : t < 1) :
    g t = 1/(4*(1-t)) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht.le)
  have hn := (root_pos t ht).ne'
  have hy := (y_pos t ht).ne'
  unfold g S z
  have h : (97/256:ℝ)*y t^3-(81/256)*y t^3 = y t^3/16 := by ring
  rw [h]
  field_simp [hy]
  have hY : y t ^2 * (1-t)=4 := by
    unfold y
    field_simp [hn]
    nlinarith [hs]
  nlinarith [hY]

theorem scalar_spectral_identity (t : ℝ) (ht : t < 1) :
    aStar t = g t+y t/E t := by
  have hp := y_pos t ht
  have he : 0 < E t := by linarith [E_ge_four t]
  have hpos : 0 ≤ S t-z t := by
    unfold S z
    nlinarith [pow_nonneg hp.le 3]
  have h : 0 ≤ S t-(z t-y t^2/E t) := by
    linarith [div_nonneg (sq_nonneg (y t)) he.le]
  unfold aStar g
  rw [max_eq_right h]
  field_simp [hp.ne',he.ne']
  <;> ring


theorem scalar_energy_integrable : IntervalIntegrable y volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (r := -(1/2:ℝ)) (by norm_num)
  have h' := (h.comp_sub_left 1).symm.const_mul 2
  norm_num at h'
  apply h'.congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  unfold y
  dsimp only
  rw [Real.rpow_neg (by linarith [ht.2] : 0 ≤ 1-t), ← Real.sqrt_eq_rpow]
  ring

theorem scalar_energy_integral : (∫ t in (0:ℝ)..1, y t) = 4 := by
  calc
    _ = ∫ t in (0:ℝ)..1, 2*(1-t)^(-(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      unfold y
      dsimp only
      rw [Real.rpow_neg (by linarith [ht.2] : 0 ≤ 1-t), ← Real.sqrt_eq_rpow]
      ring
    _ = 2*(∫ t in (0:ℝ)..1, (1-t)^(-(1/2:ℝ))) := by rw [intervalIntegral.integral_const_mul]
    _ = 2*(∫ t in (0:ℝ)..1, t^(-(1/2:ℝ))) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(1/2:ℝ))) 1]
      norm_num
    _ = 4 := by
      rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
      norm_num [Real.zero_rpow (by norm_num : -(1/2:ℝ)+1 ≠ 0)]

theorem scalar_dissipative_nonintegrable :
    ¬ IntervalIntegrable g volume 0 1 := by
  intro hg
  have h : IntervalIntegrable (fun t : ℝ => (1-t)⁻¹) volume 0 1 := by
    apply (hg.const_mul 4).congr_uIoo
    intro t ht
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    dsimp only
    rw [scalar_dissipative_identity t ht.2]
    field_simp [sub_ne_zero.mpr ht.2.ne']
  have h' := (h.comp_sub_left 1).symm
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    convert h' using 1
    · funext x
      congr 1
      ring
    · norm_num
    · norm_num
  rw [intervalIntegrable_inv_iff] at hi
  norm_num [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hi

theorem scalar_spectral_nonintegrable :
    ¬ IntervalIntegrable aStar volume 0 1 := by
  intro ha
  apply scalar_dissipative_nonintegrable
  have hm : Measurable g := by
    unfold g S z y
    fun_prop
  apply ha.mono_fun hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  by_cases h1 : t < 1
  · have hg : 0 ≤ g t := by rw [scalar_dissipative_identity t h1]; positivity
    have he : 0 < E t := by linarith [E_ge_four t]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg, scalar_spectral_identity t h1,
      abs_of_nonneg (add_nonneg hg (div_nonneg (y_pos t h1).le he.le))]
    linarith [div_nonneg (y_pos t h1).le he.le]
  · have ht1 : t = 1 := le_antisymm ht.2 (le_of_not_gt h1)
    subst t
    norm_num [g, aStar, y, E, z, S]

theorem scalar_constraints_insufficient :
    ∃ Y En Z St : ℝ → ℝ,
      (∀ t, 0 ≤ t → t < 1 →
        0 < En t ∧ 0 < Y t ∧
        HasDerivAt En (-2*Y t) t ∧
        HasDerivAt Y (2*(St t-Z t)) t ∧
        Y t^2 ≤ En t*Z t ∧ St t^4 ≤ Y t^3*Z t^3) ∧
      IntervalIntegrable Y volume 0 1 ∧
      (∀ B : ℝ, ∃ t, 0 ≤ t ∧ t < 1 ∧ B < Y t) ∧
      ¬ IntervalIntegrable (fun t => (St t-Z t)/Y t) volume 0 1 := by
  refine ⟨y,E,z,S,?_,scalar_energy_integrable,scalar_enstrophy_unbounded,scalar_dissipative_nonintegrable⟩
  intro t h0 h1
  exact ⟨by linarith [E_ge_four t], y_pos t h1, scalar_energy_identity t h1,
    scalar_enstrophy_identity t h1,scalar_dispersion_nonneg t h0 h1, scalar_sobolev_bound t⟩

end ATK.NSScalarEnergyCounterexample
#print axioms ATK.NSScalarEnergyCounterexample.scalar_energy_identity
#print axioms ATK.NSScalarEnergyCounterexample.scalar_enstrophy_identity
#print axioms ATK.NSScalarEnergyCounterexample.scalar_dispersion_nonneg
#print axioms ATK.NSScalarEnergyCounterexample.scalar_sobolev_bound
#print axioms ATK.NSScalarEnergyCounterexample.scalar_enstrophy_unbounded
#print axioms ATK.NSScalarEnergyCounterexample.scalar_dissipative_identity
#print axioms ATK.NSScalarEnergyCounterexample.scalar_spectral_identity

#print axioms ATK.NSScalarEnergyCounterexample.scalar_energy_integrable
#print axioms ATK.NSScalarEnergyCounterexample.scalar_energy_integral
#print axioms ATK.NSScalarEnergyCounterexample.scalar_dissipative_nonintegrable
#print axioms ATK.NSScalarEnergyCounterexample.scalar_spectral_nonintegrable
#print axioms ATK.NSScalarEnergyCounterexample.scalar_constraints_insufficient
