import ATK.NecessidadeRH
import ATK.ForaDaLinha

namespace ATK.RHBilateral
open ATK.Conditional.Riemann ATK.ForaDaLinha
open Filter Topology

theorem positive_branch (h : RiemannHypothesis) :
    Tendsto DN atTop (𝓝 0) :=
  ATK.NecessidadeRH.necessidade h

theorem negative_branch (h : ¬ RiemannHypothesis) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ N : ℕ, μ ≤ DN N := by
  obtain ⟨ρ⟩ := nao_riemann_iff.mp h
  exact condensacao ρ

theorem exact_dichotomy :
    (RiemannHypothesis ∧ Tendsto DN atTop (𝓝 0)) ∨
    (¬ RiemannHypothesis ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ N : ℕ, μ ≤ DN N) := by
  by_cases h : RiemannHypothesis
  · exact Or.inl ⟨h, positive_branch h⟩
  · exact Or.inr ⟨h, negative_branch h⟩

theorem floor_excludes_RH (μ : ℝ) (hp : 0 < μ)
    (hf : ∀ N : ℕ, μ ≤ DN N) : ¬ RiemannHypothesis := by
  intro h
  have hz := ATK.NecessidadeRH.rh_iff_iInf_DN.mp h
  have hl : μ ≤ ⨅ N, DN N := le_ciInf hf
  rw [hz] at hl
  exact (not_lt_of_ge hl) hp

theorem negative_iff_floor :
    ¬ RiemannHypothesis ↔ ∃ μ : ℝ, 0 < μ ∧ ∀ N : ℕ, μ ≤ DN N := by
  constructor
  · exact negative_branch
  · rintro ⟨μ, hp, hf⟩
    exact floor_excludes_RH μ hp hf

end ATK.RHBilateral
#print axioms ATK.RHBilateral.exact_dichotomy
#print axioms ATK.RHBilateral.negative_iff_floor
