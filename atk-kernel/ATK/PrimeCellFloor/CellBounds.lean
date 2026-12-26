import ATK.D3Exact.FinalCertificate
import ATK.GramSchur
open MeasureTheory Set Filter Topology Finset intervalIntegral
open scoped BigOperators
namespace ATK.PrimeCellFloor
open ATK.Conditional.Riemann (rho chi DN residualSq)
open ATK.GramBaezDuarte (S)
noncomputable def R {N : ℕ} (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  chi t⁻¹ - ∑ k : Fin N, c k * rho (k.val+1) t⁻¹
noncomputable def A {N : ℕ} (c : Fin N → ℝ) (n : ℕ) : ℝ :=
  1 - ∑ k : Fin N, c k * ((n % (k.val+1) : ℕ) : ℝ) / ((k.val:ℝ)+1)
noncomputable def f {N : ℕ} (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  R c t ^ 2 / t^2
theorem R_cell {N : ℕ} (c : Fin N → ℝ) (n : ℕ) (hn : 1 ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    R c ((n:ℝ)+u) = A c n - S c * u := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)+u := by linarith
  have hchi : chi ((n:ℝ)+u)⁻¹ = 1 := by
    apply Set.indicator_of_mem
    exact ⟨inv_pos.mpr ht, inv_le_one_of_one_le₀ (by linarith)⟩
  unfold R A S
  rw [hchi]
  have hsum : (∑ k : Fin N, c k * rho (k.val+1) ((n:ℝ)+u)⁻¹) =
      (∑ k : Fin N, c k * ((n % (k.val+1) : ℕ):ℝ)/((k.val:ℝ)+1)) +
      (∑ k : Fin N, c k / ((k.val:ℝ)+1))*u := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ExactD3.rho_inverse (k.val+1) (Nat.succ_pos _) ht,
      ExactD3.frac_cell n (k.val+1) (Nat.succ_pos _) hu hu1, Nat.cast_add,Nat.cast_one]
    ring
  rw [hsum]
  ring

theorem transformed {N : ℕ} (c : Fin N → ℝ) :
    residualSq N c = ∫ t in Ioi (0:ℝ), f c t := by
  unfold residualSq
  rw [← integral_comp_rpow_Ioi _ (show (-1:ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  norm_num [f,R, smul_eq_mul, Real.rpow_neg_one, Real.rpow_neg_natCast]
  ring
theorem integrable {N : ℕ} (c : Fin N → ℝ) : IntegrableOn (f c) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff'
    (fun t => ATK.BaezDuarteBridge.res c t ^ 2) (show (-1 : ℝ) ≠ 0 by norm_num)).2
    (ATK.BaezDuarteBridge.integrable_res_sq c)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  norm_num [f, R, ATK.BaezDuarteBridge.res, smul_eq_mul,
    Real.rpow_neg_one, Real.rpow_neg_natCast]
  ring

theorem polyMoment (a d : ℝ) : (∫ u in (0:ℝ)..1, (a+d*u)^2) = a^2+a*d+d^2/3 := by
  have he : (fun u : ℝ => (a+d*u)^2) = fun u => (a+d*u)^2*(1-u)+(a+d*u)^2*u := by
    funext u; ring
  rw [he, integral_add ((show Continuous _ from by fun_prop).intervalIntegrable _ _)
    ((show Continuous _ from by fun_prop).intervalIntegrable _ _), ExactD3.moment_left, ExactD3.moment_right]
  ring

theorem polyMoment_left (a d : ℝ) : a^2/4 ≤ a^2+a*d+d^2/3 := by
  nlinarith [sq_nonneg (d+3*a/2)]
theorem polyMoment_right (a d : ℝ) : (a+d)^2/4 ≤ a^2+a*d+d^2/3 := by
  nlinarith [sq_nonneg (d+3*a)]

theorem cell_lower {N : ℕ} (c : Fin N → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (A c n ^ 2 ≤ 4*((n:ℝ)+1)^2 * residualSq N c) ∧
    ((A c n - S c)^2 ≤ 4*((n:ℝ)+1)^2 * residualSq N c) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let a : ℝ := A c n
  let d : ℝ := -S c
  have hsub : (∫ t in (n:ℝ)..((n:ℝ)+1), f c t) = ∫ u in (0:ℝ)..1, f c (u+n) := by
    have e := intervalIntegral.smul_integral_comp_mul_add (f := f c) (a := (0:ℝ)) (b := 1) 1 (n:ℝ)
    simpa [add_comm] using e.symm
  have hfun : (∫ u in (0:ℝ)..1, f c (u+n)) =
      ∫ u in (0:ℝ)..1, (a+d*u)^2/(u+n)^2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [uIoo_of_le zero_le_one] at hu
    dsimp only [f]
    rw [show u+(n:ℝ) = (n:ℝ)+u by ring, R_cell c n hn hu.1.le hu.2]
    dsimp [a,d]
    ring
  have hmono : (∫ u in (0:ℝ)..1, (a+d*u)^2/((n:ℝ)+1)^2) ≤
      ∫ u in (0:ℝ)..1, (a+d*u)^2/(u+n)^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one ((show Continuous _ from by fun_prop).intervalIntegrable _ _)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu
      exact pow_ne_zero 2 (by linarith [hu.1])
    intro u hu
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (by linarith [hu.1]) 2)
      (pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) 2)
  rw [intervalIntegral.integral_div, polyMoment] at hmono
  have hupper : (∫ t in (n:ℝ)..((n:ℝ)+1), f c t) ≤ residualSq N c := by
    rw [transformed,intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set (integrable c)
      (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hn0.le)).eventuallyLE
  rw [hsub,hfun] at hupper
  have hh := hmono.trans hupper
  have hp : 0 < ((n:ℝ)+1)^2 := by positivity
  have hm := (div_le_iff₀ hp).1 hh
  have hleft := polyMoment_left a d
  have hright := polyMoment_right a d
  dsimp [a,d] at hleft hright hm
  constructor <;> nlinarith
#print axioms R_cell
#print axioms cell_lower
end ATK.PrimeCellFloor
