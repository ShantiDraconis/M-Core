import ATK.ForaDaLinha

namespace ATK.RHIndependentReduction
open ATK.Conditional.Riemann ATK.ForaDaLinha ATK.RiemannConcrete

theorem rh_of_approximation
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, DN N < ε) :
    RiemannHypothesis := by
  apply riemann_iff_vazio.mpr
  refine ⟨fun ρ => ?_⟩
  obtain ⟨μ, hp, hf⟩ := condensacao ρ
  obtain ⟨N, hN⟩ := h μ hp
  exact (not_lt_of_ge (hf N)) hN

theorem rh_of_coefficients
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < ε) :
    RiemannHypothesis := by
  apply rh_of_approximation
  intro ε hp
  obtain ⟨N, c, hc⟩ := h ε hp
  exact ⟨N, lt_of_le_of_lt (DN_le_residualSq N c) hc⟩

end ATK.RHIndependentReduction

#print axioms ATK.RHIndependentReduction.rh_of_approximation
#print axioms ATK.RHIndependentReduction.rh_of_coefficients
