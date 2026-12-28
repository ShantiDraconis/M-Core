import Mathlib.Tactic.NormNum
namespace ATK.MundoHipotetico
inductive Conectivo
  | e | ou | implica | equivale
  deriving DecidableEq, Repr

/-- Fórmulas sobre átomos de tipo `α`. -/
inductive Formula (α : Type*)
  | atomo : α → Formula α
  | nao : Formula α → Formula α
  | bin : Conectivo → Formula α → Formula α → Formula α

/-- Interpretação de um conectivo. -/
def Conectivo.interp : Conectivo → Prop → Prop → Prop
  | .e, p, q => p ∧ q
  | .ou, p, q => p ∨ q
  | .implica, p, q => p → q
  | .equivale, p, q => p ↔ q

/-- Semântica: cada átomo recebe uma proposição. -/
def Formula.avaliar {α : Type*} (v : α → Prop) : Formula α → Prop
  | .atomo a => v a
  | .nao φ => ¬ φ.avaliar v
  | .bin c φ ψ => c.interp (φ.avaliar v) (ψ.avaliar v)

section Leis

variable {α : Type*} (v : α → Prop) (φ ψ χ : Formula α)

theorem modus_ponens (h : (Formula.bin .implica φ ψ).avaliar v) (hφ : φ.avaliar v) :
    ψ.avaliar v := h hφ


theorem modus_ponens_guard_not_global : ¬ ∀ v : Bool → Prop, ∀ φ ψ : Formula Bool,
    (Formula.bin .implica φ ψ).avaliar v := by
  intro h
  have hh := h (fun b => b = true) (.atomo true) (.atomo false)
  have hf : false = true := hh rfl
  cases hf

theorem row731_consumer_replay (h : (Formula.bin .implica φ ψ).avaliar v)
    (hφ : φ.avaliar v) : ψ.avaliar v := modus_ponens v φ ψ h hφ

end Leis
end ATK.MundoHipotetico


#print axioms ATK.MundoHipotetico.modus_ponens
#print axioms ATK.MundoHipotetico.modus_ponens_guard_not_global
#print axioms ATK.MundoHipotetico.row731_consumer_replay
