import ATK.GeneratingLaws.LEXP
open Turing Computability ATK.LigacaoPNP ATK.ModeloPNP
namespace MCore.W03
abbrev Success (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (χ : Palavra → Bool) (w : Palavra) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (cod w))
    (some (List.map M.outputAlphabet.invFun (encodeBool (χ w)))) (p.eval (cod w).length))
theorem exact_residual (χ : Palavra → Bool) (hχ : ∀ w, w ∈ SAT ↔ χ w = true) :
    ATK.GeneratingLaws.LEXP ↔ ∀ M : TM2ComputableAux Bool Bool,
      ∀ p : Polynomial ℕ, ∃ w, ¬ Success M p χ w := by
  change (¬ EmP SAT) ↔ _
  classical
  constructor
  · intro h M p
    by_contra hf
    have all : ∀ w, Success M p χ w := by
      intro w
      by_contra hw
      exact hf ⟨w, hw⟩
    apply h
    refine ⟨χ, hχ, ⟨?_⟩⟩
    exact {
      toTM2ComputableAux := M
      time := p
      outputsFun := fun w => Classical.choice (all w)
    }
  · intro h hp
    obtain ⟨χ', hχ', ⟨run⟩⟩ := hp
    have same : χ' = χ := by
      funext w
      have hh := (hχ' w).symm.trans (hχ w)
      cases h₁ : χ' w <;> cases h₂ : χ w <;> simp [h₁, h₂] at hh ⊢
    subst χ'
    obtain ⟨w, hw⟩ := h run.toTM2ComputableAux run.time
    exact hw ⟨run.outputsFun w⟩
#print axioms exact_residual
end MCore.W03
