import ATK.D256Tail.PeriodicGramTail
import Mathlib.Analysis.PSeries
open MeasureTheory Set Filter Topology Finset intervalIntegral
namespace ATK.D256Tail

noncomputable def actualCell (h k P n : ℕ) : ℝ :=
  ∫ u in (0:ℝ)..1, profile h k P u / ((n:ℝ)+u)^2
noncomputable def approximateCell (h k P n m : ℕ) : ℝ :=
  ∫ u in (0:ℝ)..1, profile h k P u * invPartial m (u/n) / (n:ℝ)^2

theorem actualCell_bound (h k P n : ℕ) (hn : 0<n) :
    0 ≤ actualCell h k P n ∧ actualCell h k P n ≤ 1/(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hcont : ContinuousOn (fun u : ℝ => 1/((n:ℝ)+u)^2) (Set.uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero _ (by linarith [hu.1])
  have hi : IntervalIntegrable (fun u => profile h k P u/((n:ℝ)+u)^2) volume 0 1 := by
    convert (profile_integrable h k P).mul_continuousOn hcont using 1
    funext u; ring
  constructor
  · exact integral_nonneg zero_le_one (fun u hu => div_nonneg (profile_bounded h k P u).1 (sq_nonneg _))
  unfold actualCell
  calc
    _ ≤ ∫ _u in (0:ℝ)..1, 1/(n:ℝ)^2 := by
      apply integral_mono_on zero_le_one hi intervalIntegrable_const
      intro u hu
      have hnp : 0 < (n:ℝ)+u := by linarith [hu.1]
      exact (div_le_div_of_nonneg_right (profile_bounded h k P u).2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hn'.le (by linarith [hu.1]) 2))
    _ = _ := by simp

theorem approximateCell_summable (h k P m : ℕ) :
    Summable (fun j : ℕ => approximateCell h k P (j+2) m) := by
  have h2 : Summable (fun j : ℕ => 1/((j:ℝ)+2)^2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have hm : Summable (fun j : ℕ => ((m:ℝ)+1)/((j:ℝ)+2)^(m+2)) := by
    have h : Summable (fun j : ℕ => 1/((j:ℝ)+2)^(m+2)) := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2
        (Real.summable_one_div_nat_pow.mpr (by omega : 1<m+2))
    simpa only [mul_one_div] using h.mul_left ((m:ℝ)+1)
  apply (h2.add hm).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs]
  have ha := actualCell_bound h k P (j+2) (by omega)
  have he := gram_period_cell_remainder h k P (j+2) m (by omega)
  change |actualCell h k P (j+2) - approximateCell h k P (j+2) m| ≤ _ at he
  have h1 : |approximateCell h k P (j+2) m| ≤
      |actualCell h k P (j+2)| + |actualCell h k P (j+2)-approximateCell h k P (j+2) m| := by
    have := abs_add_le (actualCell h k P (j+2)) (approximateCell h k P (j+2) m-actualCell h k P (j+2))
    rw [show actualCell h k P (j+2)+(approximateCell h k P (j+2) m-actualCell h k P (j+2)) =
      approximateCell h k P (j+2) m by ring, abs_sub_comm] at this
    exact this
  rw [abs_of_nonneg ha.1] at h1
  exact h1.trans (by simpa only [Pi.add_apply,Nat.cast_add,Nat.cast_ofNat] using add_le_add ha.2 he)

theorem finite_cell_error (h k P J : ℕ) :
    |(∑ j ∈ Finset.range J, actualCell h k P (j+2)) -
      ∑ j ∈ Finset.range J, approximateCell h k P (j+2) 60| ≤ (1:ℝ)/10^16 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => ?_).trans (sixty_term_error J)
  have he := gram_period_cell_remainder h k P (j+2) 60 (by omega)
  change |actualCell h k P (j+2)-approximateCell h k P (j+2) 60| ≤ _ at he
  norm_num [Nat.cast_add] at he ⊢
  exact he

theorem integrable_tail (h k P : ℕ) :
    IntegrableOn (fun u => profile h k P u/u^2) (Ioi (2:ℝ)) := by
  have hi : IntegrableOn (fun u : ℝ => 1/u^2) (Ioi (2:ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) (by norm_num : (0:ℝ)<2)).congr_fun ?_ measurableSet_Ioi
    intro u hu
    dsimp only
    rw [Real.rpow_neg (by linarith [show (2:ℝ)<u from hu]), Real.rpow_two,one_div]
  apply hi.mono'
  · unfold profile
    exact (((measurable_fract.comp (by fun_prop)).mul (measurable_fract.comp (by fun_prop))).div (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (profile_bounded h k P u).1 (sq_nonneg _))]
      exact div_le_div_of_nonneg_right (profile_bounded h k P u).2 (sq_nonneg _)

theorem finite_period_decompose (h k P J : ℕ) (hh : 0<h) (hk : 0<k)
    (hhP : h∣P) (hkP : k∣P) :
    (∫ u in (2:ℝ)..((J:ℝ)+2), profile h k P u/u^2) =
    ∑ j ∈ Finset.range J, actualCell h k P (j+2) := by
  let F : ℝ → ℝ := fun u => profile h k P u/u^2
  let z : ℕ → ℝ := fun j => (j:ℝ)+2
  have hi := integrable_tail h k P
  have hp := sum_integral_adjacent_intervals (f:=F) (a:=z) (n:=J)
    (fun j hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp [z]; push_cast; linarith)).2
      (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by dsimp [z]; linarith [Nat.cast_nonneg (α:=ℝ) j])))))
  have hz0 : z 0 = 2 := by simp [z]
  rw [hz0] at hp
  change (∑ j ∈ Finset.range J, ∫ u in z j..z (j+1), F u) = _ at hp
  rw [show (∫ u in (2:ℝ)..((J:ℝ)+2), profile h k P u/u^2) = (∫ u in (2:ℝ)..z J, F u) from rfl, ← hp]
  apply Finset.sum_congr rfl
  intro j hj
  have ee : z (j+1) = z j+1 := by dsimp [z]; push_cast; ring
  rw [ee]
  have he := (intervalIntegral.smul_integral_comp_mul_add (f:=F) (a:=(0:ℝ)) (b:=1) 1 (z j)).symm
  simp only [one_smul,one_mul,zero_add] at he
  rw [show 1+z j=z j+1 by ring] at he
  rw [he]
  unfold actualCell
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp [F,z]
  have eu : u+((j:ℝ)+2)=((j+2:ℕ):ℝ)+u := by push_cast; ring
  rw [eu,profile_periodic h k P (j+2) hh hk hhP hkP]

theorem actual_tail_certificate (h k P : ℕ) (hh : 0<h) (hk : 0<k)
    (hhP : h∣P) (hkP : k∣P) :
    |(∫ u in Ioi (2:ℝ), profile h k P u/u^2) -
      ∑' j : ℕ, approximateCell h k P (j+2) 60| ≤ (1:ℝ)/10^16 := by
  have htop := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim := intervalIntegral_tendsto_integral_Ioi 2 (integrable_tail h k P) htop
  have hlim' : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, actualCell h k P (j+2))
      atTop (𝓝 (∫ u in Ioi (2:ℝ), profile h k P u/u^2)) :=
    hlim.congr (fun J => finite_period_decompose h k P J hh hk hhP hkP)
  have hA := (approximateCell_summable h k P 60).hasSum.tendsto_sum_nat
  have hdiff := hlim'.sub hA
  have habs := continuous_abs.continuousAt.tendsto.comp hdiff
  exact le_of_tendsto habs (Filter.Eventually.of_forall fun J => finite_cell_error h k P J)

#print axioms finite_period_decompose
#print axioms actual_tail_certificate
end ATK.D256Tail
