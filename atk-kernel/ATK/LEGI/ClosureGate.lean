import ATK.LEGI.Terminal
-- Serve a: montagem das 11 folhas no enunciado original (transporte de obstrução, resíduo exato); sem baixa.

namespace ATK.LEGI

/-- An obstruction cannot disappear merely by changing coordinates faithfully. -/
theorem obstruction_transport {X Y : Type*} {P : X → Prop} {Q : Y → Prop}
    (f : X → Y) (hf : ∀ x, P x ↔ Q (f x)) :
    (∃ x, ¬ P x) ↔ (∃ y, (∃ x, f x = y) ∧ ¬ Q y) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f x, ⟨x, rfl⟩, fun h => hx ((hf x).mpr h)⟩
  · rintro ⟨y, ⟨x, rfl⟩, hy⟩
    exact ⟨x, fun h => hy ((hf x).mp h)⟩

/-- Exact closure from arbitrarily small upper bounds on a nonnegative defect. -/
theorem residual_exact (d : ℝ) (hn : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → d < ε) : d = 0 := by
  by_contra hne
  have hp : 0 < d := lt_of_le_of_ne hn (Ne.symm hne)
  exact (lt_irrefl d) (h d hp)

/-- The original terminal consumer is retained, with every premise explicit. -/
theorem assemble_original {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (h : ATK.Oraculo.FolhasAbertas H Y) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.Oraculo.alvo_de_folhas h

end ATK.LEGI
