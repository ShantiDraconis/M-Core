import ATK.D256Tail.InverseSquareTail
import ATK.D3Exact.ConcreteCells
open MeasureTheory Set intervalIntegral
namespace ATK.D256Tail
open ATK.Conditional.Riemann (rho)
noncomputable def profile (h k P : ℕ) (u : ℝ) : ℝ :=
  Int.fract ((P:ℝ)*u/h) * Int.fract ((P:ℝ)*u/k)

theorem profile_periodic (h k P n : ℕ) (hh : 0 < h) (hk : 0 < k) (hhP : h ∣ P)
    (hkP : k ∣ P) (u : ℝ) :
    profile h k P ((n:ℝ)+u) = profile h k P u := by
  have hs (a : ℕ) (ha : 0<a) (hd : a∣P) :
      Int.fract ((P:ℝ)*((n:ℝ)+u)/a) = Int.fract ((P:ℝ)*u/a) := by
    obtain ⟨q,hq⟩ := hd
    have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have he : (P:ℝ)*((n:ℝ)+u)/a = (P:ℝ)*u/a + ((n*q:ℕ):ℝ) := by
      rw [hq]; push_cast
      field_simp
      <;> ring
    rw [he,Int.fract_add_natCast]
  unfold profile
  rw [hs h hh hhP,hs k hk hkP]

theorem profile_bounded (h k P : ℕ) (u : ℝ) : 0 ≤ profile h k P u ∧ profile h k P u ≤ 1 := by
  unfold profile
  exact ⟨mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _),
    (mul_le_mul (Int.fract_lt_one _).le (Int.fract_lt_one _).le (Int.fract_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans (by norm_num)⟩

theorem profile_integrable (h k P : ℕ) : IntervalIntegrable (profile h k P) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (profile h k P) := by
    unfold profile
    exact (measurable_fract.comp (by fun_prop)).mul (measurable_fract.comp (by fun_prop))
  apply Integrable.mono' (g := fun _ : ℝ => (1:ℝ))
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · exact hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (profile_bounded h k P u).1]
      exact (profile_bounded h k P u).2

theorem gram_scaled (h k P : ℕ) (hh : 0<h) (hk : 0<k) (hP : 0<P) :
    (∫ t in Ioi (0:ℝ), rho h t * rho k t) =
          (1/(P:ℝ)) * ∫ u in Ioi (0:ℝ), profile h k P u/u^2 := by
  let g : ℝ → ℝ := fun t => Int.fract (t/h)*Int.fract (t/k)/t^2
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have h1 : (∫ t in Ioi (0:ℝ), rho h t * rho k t) = ∫ t in Ioi (0:ℝ),g t := by
    rw [← integral_comp_rpow_Ioi _ (show (-1:ℝ)≠0 by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    norm_num [smul_eq_mul,Real.rpow_neg_one,Real.rpow_neg_natCast]
    rw [ExactD3.rho_inverse h hh ht,ExactD3.rho_inverse k hk ht]
    dsimp [g]
    ring
  have e := integral_comp_mul_left_Ioi g 0 hp
  rw [mul_zero,smul_eq_mul] at e
  have h2 : (∫ u in Ioi (0:ℝ),g ((P:ℝ)*u)) =
      (1/(P:ℝ)^2)*(∫ u in Ioi (0:ℝ),profile h k P u/u^2) := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [g,profile]
    field_simp
  rw [h2] at e
  rw [h1]
  field_simp at e ⊢
  linarith

theorem invPartial_cont (m : ℕ) : Continuous (invPartial m) := by
  unfold invPartial
  fun_prop

theorem weighted_cell_remainder (m n : ℕ) (hn : 0<n) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |g u| ≤ 1) :
    |(∫ u in (0:ℝ)..1, g u/((n:ℝ)+u)^2) -
      (∫ u in (0:ℝ)..1, g u*invPartial m (u/n)/(n:ℝ)^2)| ≤ ((m:ℝ)+1)/(n:ℝ)^(m+2) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let e : ℝ → ℝ := fun u => 1/((n:ℝ)+u)^2 - invPartial m (u/n)/(n:ℝ)^2
  have hcont : ContinuousOn (fun u : ℝ => 1/((n:ℝ)+u)^2) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero _ (by linarith [hu.1])
  have hc2 : Continuous (fun u : ℝ => invPartial m (u/n)/(n:ℝ)^2) :=
    ((invPartial_cont m).comp (continuous_id.div_const _)).div_const _
  have hge : IntervalIntegrable (fun u => g u*e u) volume 0 1 := hg.mul_continuousOn (hcont.sub hc2.continuousOn)
  have h1 : IntervalIntegrable (fun u => g u/((n:ℝ)+u)^2) volume 0 1 := by
    convert hg.mul_continuousOn hcont using 1
    funext u
    ring
  have h2 : IntervalIntegrable (fun u => g u*invPartial m (u/n)/(n:ℝ)^2) volume 0 1 := by
    convert hg.mul_continuousOn hc2.continuousOn using 1
    funext u
    ring
  have heq : (∫ u in (0:ℝ)..1, g u/((n:ℝ)+u)^2) -
      (∫ u in (0:ℝ)..1, g u*invPartial m (u/n)/(n:ℝ)^2) =
      ∫ u in (0:ℝ)..1, g u*e u := by
    rw [← integral_sub h1 h2]
    congr 1
    funext u
    dsimp [e]
    ring
  rw [heq]
  calc
    _ ≤ ∫ u in (0:ℝ)..1, |g u*e u| := abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _u in (0:ℝ)..1, ((m:ℝ)+1)/(n:ℝ)^(m+2) := by
      apply integral_mono_on zero_le_one hge.abs (intervalIntegrable_const)
      intro u hu
      rw [abs_mul]
      have h := scaled_remainder m hn' hu.1 hu.2
      dsimp [e]
      exact (mul_le_mul_of_nonneg_right (hb u hu) (abs_nonneg _)).trans (by simpa using h)
    _ = _ := by simp

theorem gram_period_cell_remainder (h k P n m : ℕ) (hn : 0<n) :
    |(∫ u in (0:ℝ)..1, profile h k P u/((n:ℝ)+u)^2) -
      (∫ u in (0:ℝ)..1, profile h k P u*invPartial m (u/n)/(n:ℝ)^2)| ≤ ((m:ℝ)+1)/(n:ℝ)^(m+2) :=
  weighted_cell_remainder m n hn _ (profile_integrable h k P) fun u _ => by
    rw [abs_of_nonneg (profile_bounded h k P u).1]
    exact (profile_bounded h k P u).2

#print axioms profile_periodic
#print axioms gram_scaled
#print axioms gram_period_cell_remainder
end ATK.D256Tail
