import ATK.Conditional.Riemann
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace ATK.FiniteFloor
open ATK.Conditional.Riemann

noncomputable def comb (N : ℕ) (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin N, c k * Int.fract (t / ((k.val : ℝ) + 1))

noncomputable def step (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

noncomputable def W (N : ℕ) (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  (step t - comb N c t)^2 / t^2

theorem comb_period (N : ℕ) (c : Fin N → ℝ) (t : ℝ) :
    comb N c (t + (N.factorial : ℝ)) = comb N c t := by
  unfold comb
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < k.val + 1 by omega)
    (show k.val + 1 ≤ N by omega)
  have hmR : (N.factorial : ℝ) = ((k.val : ℝ)+1) * (m : ℝ) := by exact_mod_cast hm
  rw [hmR, add_div, mul_div_cancel_left₀ _ (by positivity : (k.val : ℝ) + 1 ≠ 0),
    Int.fract_add_natCast]

theorem W_nonneg (N : ℕ) (c : Fin N → ℝ) (t : ℝ) : 0 ≤ W N c t :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem residual_eq_integral_W (N : ℕ) (c : Fin N → ℝ) :
    residualSq N c = ∫ t in Ioi (0 : ℝ), W N c t := by
  unfold residualSq
  rw [← integral_comp_rpow_Ioi (p := (-1 : ℝ)) _ (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  have hchi : chi t⁻¹ = step t := by
    unfold chi step
    by_cases h : 1 ≤ t
    · rw [if_pos h, indicator_of_mem]
      exact ⟨inv_pos.mpr ht0, (inv_le_one₀ ht0).mpr h⟩
    · rw [if_neg h, indicator_of_notMem]
      intro hmem
      exact h ((inv_le_one₀ ht0).mp hmem.2)
  have hrho (k : Fin N) : rho (k.val + 1) t⁻¹ =
      Int.fract (t / ((k.val : ℝ) + 1)) := by
    unfold rho
    push_cast
    congr 1
    field_simp [ht0.ne', show (k.val : ℝ) + 1 ≠ 0 by positivity]
  simp only [Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul, hchi, hrho, W, comb]
  rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_two]
  rw [div_eq_mul_inv, mul_comm]

theorem comb_bound (N : ℕ) (c : Fin N → ℝ) (t : ℝ) :
    |comb N c t| ≤ ∑ k : Fin N, |c k| := by
  unfold comb
  calc
    |∑ k : Fin N, c k * Int.fract (t / ((k.val : ℝ)+1))| ≤
        ∑ k : Fin N, |c k * Int.fract (t / ((k.val : ℝ)+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, |c k| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (t / ((k.val : ℝ)+1)))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

theorem W_integrable (N : ℕ) (c : Fin N → ℝ) :
    IntegrableOn (W N c) (Ioi 0) := by
  let A : ℝ := ∑ k : Fin N, c k / ((k.val : ℝ) + 1)
  have hnear : IntegrableOn (W N c) (Ioc 0 (1/2 : ℝ)) := by
    have hc : IntegrableOn (fun _ : ℝ => A^2) (Ioc 0 (1/2 : ℝ)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hc.congr_fun ?_ measurableSet_Ioc
    intro t ht
    have hf (k : Fin N) : Int.fract (t/((k.val : ℝ)+1)) = t/((k.val : ℝ)+1) := by
      apply Int.fract_eq_self.mpr
      constructor
      · exact div_nonneg ht.1.le (by positivity)
      · apply (div_lt_one (by positivity)).mpr
        have hk : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
        linarith [ht.2]
    have he : comb N c t = t*A := by
      unfold comb A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hf]
      ring
    unfold W step
    rw [if_neg (by linarith [ht.2]), he]
    field_simp [ht.1.ne'] <;> ring
  let B : ℝ := 1 + ∑ k : Fin N, |c k|
  have hB : 0 ≤ B := by positivity
  have hstep : Measurable step := by
    unfold step
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hcomb : Measurable (comb N c) := by
    unfold comb
    exact Finset.measurable_sum _ fun i hi => measurable_const.mul (measurable_id.div_const _).fract
  have hmeas : Measurable (W N c) := by
    unfold W
    exact ((hstep.sub hcomb).pow_const 2).div (measurable_id.pow_const 2)
  have htail_m : IntegrableOn (fun t : ℝ => B^2 * t^(-2:ℝ)) (Ioi (1/2:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : 0 < (1/2:ℝ))).const_mul _
  have htail : IntegrableOn (W N c) (Ioi (1/2:ℝ)) := by
    refine Integrable.mono' htail_m hmeas.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [show (1/2:ℝ) < t from ht]
    have hstepb : |step t| ≤ 1 := by unfold step; split <;> norm_num
    have hdiff : |step t - comb N c t| ≤ B := by
      calc
        _ ≤ |step t| + |comb N c t| := by simpa using abs_sub_le (step t) 0 (comb N c t)
        _ ≤ B := add_le_add hstepb (comb_bound N c t)
    have hsq : (step t - comb N c t)^2 ≤ B^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [Real.norm_eq_abs, abs_of_nonneg (W_nonneg N c t)]
    unfold W
    rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  have hs : Ioc (0:ℝ) (1/2) ∪ Ioi (1/2) = Ioi 0 := by
    ext t
    simp only [mem_Ioc, mem_Ioi, mem_union]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht : t ≤ (1/2:ℝ)
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [← hs]
  exact hnear.union htail


theorem W_pair_lower (N : ℕ) (c : Fin N → ℝ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    1 / (2 * ((N.factorial : ℝ) + 1)^2) ≤
      W N c t + W N c (t + (N.factorial : ℝ)) := by
  let L : ℝ := N.factorial
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast Nat.factorial_pos N
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ (1/2:ℝ) := ht.2
  have hTL : 0 < t+L := by linarith
  have hLP : 0 < L+1 := by linarith
  have hsq1 : t^2 ≤ (L+1)^2 := by
    apply pow_le_pow_left₀ ht0.le _ 2
    linarith
  have hsq2 : (t+L)^2 ≤ (L+1)^2 := by
    apply pow_le_pow_left₀ hTL.le _ 2
    linarith
  have hperiod : comb N c (t+L) = comb N c t := comb_period N c t
  have hst : step t = 0 := by unfold step; rw [if_neg (by linarith)]
  have hstL : step (t+L) = 1 := by unfold step; rw [if_pos (by linarith)]
  change 1 / (2 * (L+1)^2) ≤ W N c t + W N c (t+L)
  unfold W
  rw [hst,hstL,hperiod]
  have hA : (0 - comb N c t)^2 / (L+1)^2 ≤ (0 - comb N c t)^2 / t^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht0) hsq1
  have hB : (1 - comb N c t)^2 / (L+1)^2 ≤ (1 - comb N c t)^2 / (t+L)^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hTL) hsq2
  calc
    _ = (1/2:ℝ) / (L+1)^2 := by field_simp [show L+1 ≠ 0 by linarith] <;> ring
    _ ≤ ((0 - comb N c t)^2 + (1 - comb N c t)^2) / (L+1)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [sq_nonneg (comb N c t - 1/2)]
    _ ≤ _ := by rw [add_div]; exact add_le_add hA hB

theorem residual_uniform_positive_floor (N : ℕ) (c : Fin N → ℝ) :
    1 / (4 * ((N.factorial : ℝ)+1)^2) ≤ residualSq N c := by
  let L : ℝ := N.factorial
  let f := W N c
  have hL : (1:ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos N)
  have hI : IntegrableOn f (Ioi 0) := W_integrable N c
  have hA : IntegrableOn f (Ioc 0 (1/2:ℝ)) := hI.mono_set (fun _ hx => hx.1)
  have hB : IntegrableOn f (Ioc L (L+1/2)) := hI.mono_set (fun _ hx => by
    have : L < _ := hx.1
    exact lt_of_le_of_lt (by linarith : 0 ≤ L) this)
  have hB' : IntervalIntegrable f volume L (1/2+L) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
    simpa [add_comm] using hB
  have hshift : IntegrableOn (fun t => f (t+L)) (Ioc 0 (1/2:ℝ)) := by
    have h := hB'.comp_add_right L
    have h' : IntervalIntegrable (fun t => f (t+L)) volume 0 (1/2) := by
      simpa using h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h'
  have hp := setIntegral_ge_of_const_le (s := Ioc (0:ℝ) (1/2)) (μ := volume)
    measurableSet_Ioc measure_Ioc_lt_top.ne
    (f := fun t => f t + f (t+L))
    (c := 1/(2*(L+1)^2))
    (fun t ht => W_pair_lower N c ht) (hA.add hshift)
  have hmeasure : volume.real (Ioc (0:ℝ) (1/2)) = (1/2:ℝ) := by
    rw [Real.volume_real_Ioc]
    norm_num
  rw [hmeasure, integral_add hA hshift] at hp
  have htrans : (∫ t in Ioc (0:ℝ) (1/2), f (t+L)) =
      ∫ t in Ioc L (L+1/2), f t := by
    have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=(1/2:ℝ)) f L
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
      intervalIntegral.integral_of_le (by linarith : (0:ℝ)+L ≤ (1/2:ℝ)+L)] at h
    simpa [add_comm] using h
  rw [htrans] at hp
  have hd : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc L (L+1/2)) :=
    Ioc_disjoint_Ioc_of_le (by linarith)
  have hsub : Ioc (0:ℝ) (1/2) ∪ Ioc L (L+1/2) ⊆ Ioi 0 := by
    rintro x (hx | hx)
    · exact hx.1
    · exact lt_of_le_of_lt (by linarith : (0:ℝ) ≤ L) hx.1
  have hmono : ∫ x in Ioc (0:ℝ) (1/2) ∪ Ioc L (L+1/2), f x ≤ ∫ x in Ioi (0:ℝ), f x :=
    setIntegral_mono_set hI (ae_of_all _ (W_nonneg N c)) hsub.eventuallyLE
  rw [setIntegral_union hd measurableSet_Ioc hA hB] at hmono
  rw [residual_eq_integral_W]
  change 1 / (4 * (L+1)^2) ≤ ∫ t in Ioi (0:ℝ), f t
  calc
    _ = 1 / (2 * (L+1)^2) * (1/2:ℝ) := by field_simp [show L+1 ≠ 0 by linarith] <;> ring
    _ ≤ _ := by rw [mul_comm, ← smul_eq_mul]; exact hp.trans hmono

theorem DN_floor (N : ℕ) :
    1 / (4*((N.factorial : ℝ)+1)^2) ≤ DN N :=
  le_ciInf fun c => residual_uniform_positive_floor N c

theorem DN_pos_unconditional (N : ℕ) : 0 < DN N :=
  lt_of_lt_of_le (by positivity) (DN_floor N)

#print axioms W_pair_lower
#print axioms residual_uniform_positive_floor
#print axioms DN_floor
#print axioms DN_pos_unconditional
#print axioms comb_period
#print axioms residual_eq_integral_W
#print axioms W_nonneg
#print axioms comb_bound
#print axioms W_integrable
end ATK.FiniteFloor
