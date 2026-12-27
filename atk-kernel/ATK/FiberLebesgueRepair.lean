import ATK.FiberThresholdRepair
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set
open scoped ENNReal

namespace ATK.FiberLebesgueRepair
open ATK.FiberThresholdRepair

/-- The actual historical R² / first projection / |second coordinate| toy
model satisfies the repaired finite-control obstruction in Lebesgue measure. -/
theorem real_product_noncontrol :
    FiniteNonControl (Prod.fst : ℝ × ℝ → ℝ)
      (fun z : ℝ × ℝ => ENNReal.ofReal |z.2|) volume := by
  rintro ⟨F,hm,h⟩
  rw [Measure.volume_eq_prod] at h
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have hxF : F x < ⊤ := (hx.exists.choose_spec).2
  have hbound : ∀ᵐ y : ℝ ∂volume, y ≤ (F x).toReal := by
    filter_upwards [hx] with y hy
    have h' := ENNReal.toReal_mono hxF.ne hy.1
    rw [ENNReal.toReal_ofReal (abs_nonneg y)] at h'
    exact (le_abs_self y).trans h'
  rw [ae_iff] at hbound
  have hz : volume (Ioi (F x).toReal) = 0 := by
    simpa only [not_le, Ioi] using hbound
  rw [Real.volume_Ioi] at hz
  exact ENNReal.top_ne_zero hz

theorem real_product_threshold_obstruction :
    ∃ n : ℕ, ¬ ∃ Q : ℝ → Bool, Measurable Q ∧
      ∀ᵐ z : ℝ × ℝ ∂volume,
        (ENNReal.ofReal |z.2| ≤ (n : ℝ≥0∞)) ↔ Q z.1 = true := by
  apply threshold_obstruction (π := Prod.fst) (R := fun z : ℝ × ℝ => ENNReal.ofReal |z.2|) (μ := volume)
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  · exact real_product_noncontrol

end ATK.FiberLebesgueRepair

#print axioms ATK.FiberLebesgueRepair.real_product_noncontrol
#print axioms ATK.FiberLebesgueRepair.real_product_threshold_obstruction
