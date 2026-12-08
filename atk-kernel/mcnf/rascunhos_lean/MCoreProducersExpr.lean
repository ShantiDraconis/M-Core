import Mathlib

/-!
# MCore.Producers — produtores expostos + identidade estrutural das expressões

Sem `sorry`, sem `axiom`. NÃO compilado (sem Lean/Mathlib neste ambiente): rode `lake build`.

Parte A: os produtores terminais como `Prop` (enunciados, NÃO provas). Só RH e Beal têm
enunciado direto na Mathlib; os outros cinco ficam de fora porque a Mathlib não os enuncia
(inventar um enunciado aqui seria trocar o problema por uma sombra).

Parte B: a ideia do documento de expansão (identidade estrutural distinta, valor numérico
igual) formalizada: `0/2`, `0/π` e `0^1` são expressões diferentes e avaliam todas a `0`.
Isto classifica expressões; não preenche nenhuma lacuna de nenhum produtor.
-/

open Real

namespace MCore.Producers

/-! ## A. Produtores terminais como enunciados -/

/-- Produtor de RH: o enunciado da Mathlib. -/
def RHProducer : Prop := RiemannHypothesis

/-- Produtor de Beal: `A^x + B^y = C^z` com expoentes ≥ 3 e bases positivas
implica um primo comum às três bases. -/
def BealProducer : Prop :=
  ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z →
    A ^ x + B ^ y = C ^ z →
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-! ## B. Expressões com identidade estrutural -/

inductive Expr where
  | const : ℝ → Expr
  | div : Expr → Expr → Expr
  | pow : Expr → Expr → Expr
  deriving Inhabited

/-- Avaliação numérica (divisão e potência reais da Mathlib: `x/0 = 0`, `rpow`). -/
noncomputable def Expr.eval : Expr → ℝ
  | .const c => c
  | .div a b => a.eval / b.eval
  | .pow a b => a.eval ^ b.eval

open Expr

/-- `0/2` -/
def z02 : Expr := div (const 0) (const 2)
/-- `0/π` -/
noncomputable def z0pi : Expr := div (const 0) (const π)
/-- `0^1` -/
def z01 : Expr := pow (const 0) (const 1)

lemma eval_z02 : z02.eval = 0 := by simp [z02, Expr.eval]
lemma eval_z0pi : z0pi.eval = 0 := by simp [z0pi, Expr.eval]
lemma eval_z01 : z01.eval = 0 := by simp [z01, Expr.eval]

lemma z02_ne_z0pi : z02 ≠ z0pi := by
  intro h
  have h2 : (2 : ℝ) = π := by
    simpa [z02, z0pi] using h
  have := Real.pi_gt_three
  linarith

lemma z02_ne_z01 : z02 ≠ z01 := by
  intro h
  cases h

lemma z0pi_ne_z01 : z0pi ≠ z01 := by
  intro h
  cases h

/-- Resumo: três expressões estruturalmente distintas, mesmo valor numérico. -/
theorem distintas_mesmo_valor :
    z02 ≠ z0pi ∧ z02 ≠ z01 ∧ z0pi ≠ z01 ∧
    z02.eval = z0pi.eval ∧ z0pi.eval = z01.eval :=
  ⟨z02_ne_z0pi, z02_ne_z01, z0pi_ne_z01, by rw [eval_z02, eval_z0pi],
    by rw [eval_z0pi, eval_z01]⟩

end MCore.Producers

#print axioms MCore.Producers.distintas_mesmo_valor
