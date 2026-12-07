import Mathlib
namespace ATK.YMPhysicalScale

-- Scalar consequences only; spectral identification and Wilson bounds are separate.
theorem physical_gap {a m c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : c * a ≤ m) : 0 < c ∧ c ≤ m / a :=
  ⟨hc, (le_div_iff₀ ha).2 h⟩

theorem gap_of_exp_bound {T d q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (h : Real.exp (-T * d) ≤ q) :
    0 < -Real.log q / T ∧ -Real.log q / T ≤ d := by
  have hl : Real.log q < 0 := Real.log_neg hq hq1
  have hh := Real.log_le_log (Real.exp_pos (-T * d)) h
  rw [Real.log_exp] at hh
  exact ⟨div_pos (by linarith) hT, (div_le_iff₀ hT).2 (by nlinarith)⟩

theorem positive_lattice_gap_insufficient {a : ℝ} (ha : 0 < a) :
    0 < a^2 ∧ a^2 / a = a := by
  refine ⟨by positivity, ?_⟩
  field_simp [ne_of_gt ha]

end ATK.YMPhysicalScale
#print axioms ATK.YMPhysicalScale.physical_gap
#print axioms ATK.YMPhysicalScale.gap_of_exp_bound
#print axioms ATK.YMPhysicalScale.positive_lattice_gap_insufficient
