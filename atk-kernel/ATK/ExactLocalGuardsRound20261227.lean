import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact declaration slices for rows 2060, 2061, 1625.
These are local case/domain guards, not universal mathematical obligations. -/
namespace CriticalBarrier
structure ParameterGap where
  sensitivity : Nat
  distance : Nat
  deriving DecidableEq, Repr

namespace ParameterGap

def weight (g : ParameterGap) : Nat := g.sensitivity * g.distance

theorem zero_sensitivity_zero_weight (g : ParameterGap)
    (h : g.sensitivity = 0) : g.weight = 0 := by
  simp [weight, h]

theorem zero_distance_zero_weight (g : ParameterGap)
    (h : g.distance = 0) : g.weight = 0 := by
  simp [weight, h]

end ParameterGap

theorem sensitivity_not_global : ¬ ∀ g : ParameterGap, g.sensitivity = 0 := by
  intro h
  have hh := h ⟨1,1⟩
  norm_num at hh

theorem distance_not_global : ¬ ∀ g : ParameterGap, g.distance = 0 := by
  intro h
  have hh := h ⟨1,1⟩
  norm_num at hh

theorem row2060_consumer (g : ParameterGap) (h : g.sensitivity = 0) : g.weight = 0 :=
  ParameterGap.zero_sensitivity_zero_weight g h

theorem row2061_consumer (g : ParameterGap) (h : g.distance = 0) : g.weight = 0 :=
  ParameterGap.zero_distance_zero_weight g h
end CriticalBarrier

namespace ATK.VerifiedAuxiliary
theorem bsd_recover_h22 (h11 h12 h22 R : ℝ)
    (h11ne : h11 ≠ 0) (hR : R = h11 * h22 - h12 ^ 2) :
    h22 = (R + h12 ^ 2) / h11 := by
  apply (eq_div_iff h11ne).2
  nlinarith [hR]


theorem row1625_guard_required :
    ¬ ∀ h11 h12 h22 R : ℝ, R = h11*h22-h12^2 → h22 = (R+h12^2)/h11 := by
  intro h
  have hh := h 0 0 1 0 (by norm_num)
  norm_num at hh

theorem row1625_consumer (h11 h12 h22 R : ℝ)
    (h11ne : h11 ≠ 0) (hR : R = h11 * h22 - h12 ^ 2) :
    h22 = (R+h12^2)/h11 :=
  bsd_recover_h22 h11 h12 h22 R h11ne hR
end ATK.VerifiedAuxiliary

#print axioms CriticalBarrier.ParameterGap.zero_sensitivity_zero_weight
#print axioms CriticalBarrier.ParameterGap.zero_distance_zero_weight
#print axioms CriticalBarrier.sensitivity_not_global
#print axioms CriticalBarrier.distance_not_global
#print axioms CriticalBarrier.row2060_consumer
#print axioms CriticalBarrier.row2061_consumer
#print axioms ATK.VerifiedAuxiliary.bsd_recover_h22
#print axioms ATK.VerifiedAuxiliary.row1625_guard_required
#print axioms ATK.VerifiedAuxiliary.row1625_consumer

