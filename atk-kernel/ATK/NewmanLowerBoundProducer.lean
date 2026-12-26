import Mathlib
namespace ATK.NewmanLowerBoundProducer
variable (Z : ℝ → Prop)
theorem lower_of_failure
    (mono : ∀ a b : ℝ, a ≤ b → Z a → Z b)
    (t : ℝ) (failure : ¬ Z t) :
    BddBelow {s : ℝ | Z s} := by
  refine ⟨t, ?_⟩
  intro s hs
  change Z s at hs
  by_contra hn
  exact failure (mono s t (le_of_lt (lt_of_not_ge hn)) hs)
theorem failure_of_lower
    (h : BddBelow {s : ℝ | Z s}) : ∃ t : ℝ, ¬ Z t := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b-1, fun hz => ?_⟩
  have hh : b ≤ b-1 := hb (show b-1 ∈ {s : ℝ | Z s} from hz)
  linarith
theorem lower_iff_failure
    (mono : ∀ a b : ℝ, a ≤ b → Z a → Z b) :
    BddBelow {s : ℝ | Z s} ↔ ∃ t : ℝ, ¬ Z t :=
  ⟨failure_of_lower Z, fun ⟨t,h⟩ => lower_of_failure Z mono t h⟩
theorem lower_of_nonreal_zero (H : ℝ → ℂ → ℂ)
    (mono : ∀ a b : ℝ, a ≤ b →
      (∀ z, H a z = 0 → z.im = 0) →
      (∀ z, H b z = 0 → z.im = 0))
    (t : ℝ) (z : ℂ) (hz : H t z = 0) (hn : z.im ≠ 0) :
    BddBelow {s : ℝ | ∀ w, H s w = 0 → w.im = 0} :=
  lower_of_failure _ mono t (fun h => hn (h z hz))
end ATK.NewmanLowerBoundProducer
#print axioms ATK.NewmanLowerBoundProducer.lower_of_failure
#print axioms ATK.NewmanLowerBoundProducer.failure_of_lower
#print axioms ATK.NewmanLowerBoundProducer.lower_iff_failure
#print axioms ATK.NewmanLowerBoundProducer.lower_of_nonreal_zero
