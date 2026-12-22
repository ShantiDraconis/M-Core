import ATK.RiemannConcrete
import ATK.BaezDuarteBridge

namespace ATK.DiagonalWitness

open ATK.Conditional.Riemann

def ApproximationWitness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < ε

theorem inf_zero_of_approximation (h : ApproximationWitness) :
    (⨅ N : ℕ, DN N) = 0 := by
  have hn : 0 ≤ (⨅ N : ℕ, DN N) := le_ciInf DN_nonneg
  refine le_antisymm ?_ hn
  by_contra! hp
  obtain ⟨N, c, hc⟩ := h ((⨅ n : ℕ, DN n) / 2) (by linarith)
  have hb : (⨅ n : ℕ, DN n) ≤ DN N :=
    ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact DN_nonneg n⟩ N
  have hd := ATK.RiemannConcrete.DN_le_residualSq N c
  linarith

theorem approximation_of_inf_zero (h : (⨅ N : ℕ, DN N) = 0) :
    ApproximationWitness := by
  intro ε he
  by_contra! hn
  have hb : ε ≤ (⨅ N : ℕ, DN N) := by
    refine le_ciInf fun N => ?_
    unfold DN
    exact le_ciInf (hn N)
  rw [h] at hb
  linarith

theorem approximation_iff_inf_zero :
    ApproximationWitness ↔ (⨅ N : ℕ, DN N) = 0 :=
  ⟨inf_zero_of_approximation, approximation_of_inf_zero⟩

theorem riemann_of_approximation (h : ApproximationWitness) :
    RiemannHypothesis :=
  ATK.BaezDuarteBridge.riemann_of_iInf_zero (inf_zero_of_approximation h)

end ATK.DiagonalWitness

#print axioms ATK.DiagonalWitness.inf_zero_of_approximation
#print axioms ATK.DiagonalWitness.approximation_of_inf_zero
#print axioms ATK.DiagonalWitness.approximation_iff_inf_zero
#print axioms ATK.DiagonalWitness.riemann_of_approximation
