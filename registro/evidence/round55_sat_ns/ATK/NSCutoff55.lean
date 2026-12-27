import ATK.NSFrozenRepair55
namespace CriticalBarrierClayTarget

theorem cutoff_budget (ν Λ : ℝ) (hν : 0 < ν)
    (hΛ : max 10 (Real.sqrt (4*C_error/ν)) ≤ Λ) :
    C_error * Λ^(-0.5 : ℝ) ≤ ν * Λ^2 / 4 := by
  have hten : (10:ℝ) ≤ Λ := (le_max_left _ _).trans hΛ
  have hpos : 0 ≤ Λ := by linarith
  have hc : 0 ≤ C_error := by rw [C_error_eq]; norm_num
  have hr : 0 ≤ 4*C_error/ν := by positivity
  have hs : Real.sqrt (4*C_error/ν) ≤ Λ := (le_max_right _ _).trans hΛ
  have hsq : 4*C_error/ν ≤ Λ^2 := by
    nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg (4*C_error/ν),
      mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hpos (Real.sqrt_nonneg (4*C_error/ν)))]
  have hb : 4*C_error ≤ ν*Λ^2 := by
    have h := (div_le_iff₀ hν).mp hsq
    linarith
  have hpow : Λ^(-0.5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  calc
    C_error * Λ^(-0.5:ℝ) ≤ C_error := by simpa using mul_le_mul_of_nonneg_left hpow hc
    _ ≤ ν*Λ^2/4 := by linarith

theorem cutoff_absorption_margin (ν Λ : ℝ) (hν : 0 < ν)
    (hΛ : max 10 (Real.sqrt (4*C_error/ν)) ≤ Λ) :
    ν*Λ^2 - (kappa ν Λ + C_error * Λ^(-0.5 : ℝ)) ≥ ν*Λ^2/2 :=
  absorption_margin ν Λ hν (lt_of_lt_of_le (by norm_num : (0:ℝ)<10) ((le_max_left _ _).trans hΛ)) (cutoff_budget ν Λ hν hΛ)
#print axioms cutoff_budget
#print axioms cutoff_absorption_margin
end CriticalBarrierClayTarget
