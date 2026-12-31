import ATK.ForaDaLinha

namespace ATK.RHRightEscapeCandidate
open ATK.ZetaSimetria ATK.ForaDaLinha ATK.RiemannConcrete ATK.Conditional.Riemann

/-- Only the actual right-hand witness needs an escape; no sequence-limit
or external GRH theorem is required. This is a sufficient criterion, not a
producer of the escape. Concrete Lean 4.35 integration pending. -/
theorem rh_of_right_escape
    (escape : ∀ σ ∈ Z, 1 / 2 < σ.re →
      ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < m σ ^ 2) :
    RiemannHypothesis := by
  apply riemann_iff_vazio.mpr
  refine ⟨fun ρ => ?_⟩
  obtain ⟨σ, hσ, hre⟩ := lado_direito ρ
  obtain ⟨N, c, hc⟩ := escape σ hσ hre
  exact (not_lt_of_ge (piso_residual hσ.1 hre hσ.2.2 c)) hc

/-- Noncircularity guard: the candidate escape is equivalent to RH. -/
theorem right_escape_iff_rh :
    (∀ σ ∈ Z, 1 / 2 < σ.re →
      ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < m σ ^ 2) ↔
    RiemannHypothesis := by
  constructor
  · exact rh_of_right_escape
  · intro h σ hσ hre
    exact ((riemann_iff_vazio.mp h).false ⟨σ, hσ, ne_of_gt hre⟩).elim

#print axioms rh_of_right_escape
#print axioms right_escape_iff_rh
end ATK.RHRightEscapeCandidate
