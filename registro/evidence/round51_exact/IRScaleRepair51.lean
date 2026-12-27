import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace IRScaleRepair51
-- Exact scalar premise of historical IR_slavery_implies_mass_gap
-- with its undefined GaugeCurvature made explicit.
def OldPremise (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ scale₀ : ℝ, ∀ scale ≤ scale₀, c * scale ≥ 1/ε

theorem old_impossible_nonneg {c : ℝ} (hc : 0 ≤ c) : ¬ OldPremise c := by
  intro h
  obtain ⟨s₀, hs₀⟩ := h 1 (by norm_num)
  have hx : min s₀ 0 ≤ s₀ := min_le_left _ _
  have hy : min s₀ 0 ≤ 0 := min_le_right _ _
  have hprod := mul_nonpos_of_nonneg_of_nonpos hc hy
  have hh := hs₀ (min s₀ 0) hx
  norm_num at hh
  linarith

theorem old_iff_negative (c : ℝ) : OldPremise c ↔ c < 0 := by
  constructor
  · intro h
    by_contra hc
    exact old_impossible_nonneg (le_of_not_gt hc) h
  · intro hc ε hε
    refine ⟨(1/ε)/c, ?_⟩
    intro s hs
    have h := mul_le_mul_of_nonpos_left hs hc.le
    have he : c * ((1/ε)/c) = 1/ε := by field_simp [hc.ne]
    rwa [he] at h

-- Physical positive scale: corrected inverse profile (not a Yang-Mills model).
def InversePremise (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → c/s ≥ 1/ε

theorem inverse_iff_positive (c : ℝ) : InversePremise c ↔ 0 < c := by
  constructor
  · intro h
    obtain ⟨s₀, hs₀, h⟩ := h 1 (by norm_num)
    have hp := h s₀ hs₀ le_rfl
    norm_num at hp
    have : 0 < c / s₀ := lt_of_lt_of_le zero_lt_one hp
    exact (div_pos_iff.mp this).elim (fun x => x.1) (fun x => False.elim (x.2.not_gt hs₀))
  · intro hc ε hε
    refine ⟨c*ε, mul_pos hc hε, ?_⟩
    intro s hs hle
    apply (le_div_iff₀ hs).2
    have h := (div_le_iff₀ hε).2 hle
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

end IRScaleRepair51
#print axioms IRScaleRepair51.old_impossible_nonneg
#print axioms IRScaleRepair51.old_iff_negative
#print axioms IRScaleRepair51.inverse_iff_positive
