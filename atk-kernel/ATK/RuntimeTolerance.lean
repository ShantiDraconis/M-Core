import ATK.LigacaoPNP

namespace MCore.Frontier
open Turing Computability StateTransition ATK.LigacaoPNP

/-- Exact input alphabet and language semantics from the original ATK EmPQ. -/
theorem native_EmP_iff_tolerance (L : Linguagem) :
    EmPQ L ↔ ∃ χ : Palavra → Bool, (∀ w, w ∈ L ↔ χ w=true) ∧
      ∃ A : TM2Computable cod encodeBool χ, ∃ K : ℕ,
        ∀ w, 1/((K:ℚ)+1) ≤ machineTolerance A w := by
  rfl

theorem native_not_EmP_iff_tolerance (L : Linguagem) :
    ¬ EmPQ L ↔ ∀ χ : Palavra → Bool, (∀ w, w∈L ↔ χ w=true) →
      ∀ A : TM2Computable cod encodeBool χ, ∀ K : ℕ,
        ∃ w, machineTolerance A w < 1/((K:ℚ)+1) := by
  rw [native_EmP_iff_tolerance]
  push Not
  rfl

end MCore.Frontier
#print axioms MCore.Frontier.natural_budget_exists
#print axioms MCore.Frontier.exponentBudget_le_iff
#print axioms MCore.Frontier.tolerance_threshold
#print axioms MCore.Frontier.polynomial_shifted_power
#print axioms MCore.Frontier.polytime_iff_machine_tolerance
#print axioms MCore.Frontier.native_EmP_iff_tolerance
#print axioms MCore.Frontier.native_not_EmP_iff_tolerance
