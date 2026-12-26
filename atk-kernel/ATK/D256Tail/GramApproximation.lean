import ATK.D256Tail.SeparatedGramTail
import ATK.GramDois
open MeasureTheory Set intervalIntegral
namespace ATK.D256Tail
open ATK.Conditional.Riemann (rho)

theorem profile_integrable_Ioi (h k P : ℕ) (hh : 0<h) (hk : 0<k) (hP : 0<P) :
    IntegrableOn (fun u => profile h k P u/u^2) (Ioi (0:ℝ)) := by
  let g : ℝ → ℝ := fun t => Int.fract (t/h)*Int.fract (t/k)/t^2
  have hi : IntegrableOn (fun t => rho h t * rho k t) (Ioi (0:ℝ)) :=
    ATK.GramBaezDuarte.integrable_mul (ATK.GramBaezDuarte.memLp_rho hh)
      (ATK.GramBaezDuarte.memLp_rho hk)
  have hg : IntegrableOn g (Ioi 0) := by
    have h0 := (integrableOn_Ioi_comp_rpow_iff'
      (fun t => rho h t * rho k t) (show (-1:ℝ)≠0 by norm_num)).2 hi
    refine h0.congr_fun ?_ measurableSet_Ioi
    intro t ht
    norm_num [smul_eq_mul,Real.rpow_neg_one,Real.rpow_neg_natCast]
    rw [ExactD3.rho_inverse h hh ht,ExactD3.rho_inverse k hk ht]
    dsimp [g]
    ring
  have hp : (0:ℝ)<P := by exact_mod_cast hP
  have hs := (integrableOn_Ioi_comp_mul_left_iff g 0 hp).2 (by simpa using hg)
  have hs' : IntegrableOn (fun u : ℝ => (P:ℝ)^2*g ((P:ℝ)*u)) (Ioi 0) := hs.const_mul ((P:ℝ)^2)
  refine hs'.congr_fun ?_ measurableSet_Ioi
  intro u hu
  dsimp [g,profile]
  field_simp

noncomputable def gramApprox (h k P : ℕ) : ℝ :=
  (1/(P:ℝ))*((∫ u in (0:ℝ)..2, profile h k P u/u^2)+separatedTail h k P 60)

theorem gram_approx_error (h k P : ℕ) (hh : 0<h) (hk : 0<k) (hP : 0<P)
    (hhP : h∣P) (hkP : k∣P) :
    |(∫ t in Ioi (0:ℝ),rho h t*rho k t)-gramApprox h k P| ≤
      1/((P:ℝ)*10^16) := by
  have hp : (0:ℝ)<P := by exact_mod_cast hP
  have hi := profile_integrable_Ioi h k P hh hk hP
  have hsplit : (∫ u in Ioi (0:ℝ),profile h k P u/u^2) =
    (∫ u in (0:ℝ)..2, profile h k P u/u^2) + ∫ u in Ioi (2:ℝ), profile h k P u/u^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (by norm_num))),
      Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [gram_scaled h k P hh hk hP, hsplit,gramApprox]
  have he : 1/(P:ℝ)*((∫ u in (0:ℝ)..2,profile h k P u/u^2)+(∫ u in Ioi (2:ℝ),profile h k P u/u^2)) -
    1/(P:ℝ)*((∫ u in (0:ℝ)..2,profile h k P u/u^2)+separatedTail h k P 60) =
      (1/(P:ℝ))*((∫ u in Ioi (2:ℝ), profile h k P u/u^2)-separatedTail h k P 60) := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/(P:ℝ)))]
  exact (mul_le_mul_of_nonneg_left (separated_tail_certificate h k P hh hk hhP hkP) (by positivity)).trans_eq (by ring)

theorem gram_matrix_approx_error {N : ℕ} (i j : Fin N) :
    let h := i.val+1
    let k := j.val+1
    let P := Nat.lcm h k
    |ATK.GramBaezDuarte.G N i j - gramApprox h k P| ≤ 1/((P:ℝ)*10^16) := by
  dsimp
  unfold ATK.GramBaezDuarte.G
  exact gram_approx_error _ _ _ (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)

#print axioms gram_matrix_approx_error
#print axioms profile_integrable_Ioi
#print axioms gram_approx_error
end ATK.D256Tail
