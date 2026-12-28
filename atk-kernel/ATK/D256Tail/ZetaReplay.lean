import ATK.D256Tail.PrimitiveReplay
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ZetaValues

open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail
set_option maxHeartbeats 2000000

theorem invPow_integral (j M : ℕ) (hM : 0<M) :
    (∫ x in Ioi (M:ℝ), 1/x^(j+2)) = 1/(((j:ℝ)+1)*(M:ℝ)^(j+1)) := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have he : (∫ x in Ioi (M:ℝ), 1/x^(j+2)) =
      ∫ x in Ioi (M:ℝ), x ^ (-((j+2:ℕ):ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [Real.rpow_neg (hm.le.trans (Set.mem_Ioi.mp hx).le),Real.rpow_natCast,one_div]
  rw [he,integral_Ioi_rpow_of_lt (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j] : -((j+2:ℕ):ℝ)< -1) hm]
  rw [show -((j+2:ℕ):ℝ)+1 = -((j+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg hm.le,Real.rpow_natCast]
  push_cast
  field_simp
  <;> ring

theorem invPow_antitone (j M : ℕ) (hM : 0<M) :
    AntitoneOn (fun x : ℝ => 1/x^(j+2)) (Ici (M:ℝ)) := by
  intro x hx y hy hxy
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hx0 : 0<x := hm.trans_le hx
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hxy _)

theorem invPow_integrable (j M : ℕ) (hM : 0<M) :
    IntegrableOn (fun x : ℝ => 1/x^(j+2)) (Ioi (M:ℝ)) := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have he : (fun x : ℝ => x ^ (-((j+2:ℕ):ℝ))) = fun x => 1/x^(j+2) := by
    funext x
    rw [Real.rpow_neg_eq_inv_rpow,Real.rpow_natCast,one_div,inv_pow]
  rw [←he]
  exact integrableOn_Ioi_rpow_of_lt (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]) hm

theorem ztail_remainder (j M : ℕ) (hM : 1≤M) :
    (1:ℝ)/(((j:ℝ)+1)*((M+1:ℕ):ℝ)^(j+1)) ≤
      ∑' n : ℕ, 1/(((n+M+1:ℕ):ℝ)^(j+2)) ∧
    (∑' n : ℕ, 1/(((n+M+1:ℕ):ℝ)^(j+2))) ≤
      1/(((j:ℝ)+1)*(M:ℝ)^(j+1)) := by
  have hpos : 0<M := hM
  let f : ℝ → ℝ := fun x => 1/x^(j+2)
  have hnn (L : ℕ) (hL : 0<L) : ∀ t ∈ Ioi (L:ℝ), 0 ≤ f t := by
    intro t ht
    have ht' : 0<t := lt_trans (by exact_mod_cast hL) (Set.mem_Ioi.mp ht)
    dsimp [f]
    positivity
  have hs : Summable (fun n : ℕ => f (n:ℝ)) :=
    (Real.summable_one_div_nat_pow.mpr (by omega))
  have upper := AntitoneOn.tsum_comp_add_le_integral (f:=f) M
    (invPow_antitone j M hpos) (invPow_integrable j M hpos) (hnn M hpos)
  have lower := AntitoneOn.integral_le_tsum_comp_add (f:=f) (M+1)
    (invPow_antitone j (M+1) (by omega)) hs (hnn (M+1) (by omega))
  dsimp only [f] at upper lower
  rw [invPow_integral j M hpos] at upper
  rw [invPow_integral j (M+1) (by omega)] at lower
  exact ⟨by simpa only [←Nat.add_assoc] using lower,upper⟩

theorem ztail_basel : ztail 0 = Real.pi^2/6-1 := by
  have hs := hasSum_zeta_two.summable
  have h := hs.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at h
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at h
  norm_num at h
  unfold ztail
  norm_num
  linarith

#print axioms invPow_integral
#print axioms ztail_remainder
#print axioms ztail_basel
end ATK.D256Tail
