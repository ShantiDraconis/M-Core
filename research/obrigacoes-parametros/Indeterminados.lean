/-
  SPDX-License-Identifier: CC0-1.0
  Extensao de `Indet` (repositorio The-Algebra-of-Ideterminate-I, ramo indet-adaptadores):
  um unico `I` passa a ser uma familia de constantes distintas.
  NAO COMPILADO.
-/
import Mathlib.Tactic

namespace IndetFamilia

/-- As sete formas classicas e `polo` (a / 0 com a ≠ 0). -/
inductive Forma
  | zeroSobreZero | infSobreInf | zeroVezesInf | infMenosInf
  | zeroElevZero | umElevInf | infElevZero | polo
  deriving DecidableEq, Repr

/-- Prioridade: ESCOLHA DE PROJETO, troque se a sua teoria pedir outra. -/
def Forma.posto : Forma → ℕ
  | .zeroSobreZero => 7 | .infSobreInf => 6 | .zeroVezesInf => 5 | .infMenosInf => 4
  | .zeroElevZero => 3 | .umElevInf => 2 | .infElevZero => 1 | .polo => 0

def junta (f g : Forma) : Forma := if f.posto ≤ g.posto then g else f

theorem junta_comm (f g : Forma) : junta f g = junta g f := by
  cases f <;> cases g <;> rfl

theorem junta_assoc (f g h : Forma) : junta (junta f g) h = junta f (junta g h) := by
  cases f <;> cases g <;> cases h <;> rfl

theorem junta_idem (f : Forma) : junta f f = f := by
  cases f <;> rfl

/-- Um numero e um valor determinado ou uma das constantes. -/
inductive Num (α : Type*)
  | val : α → Num α
  | ind : Forma → Num α
  deriving DecidableEq

namespace Num
variable {α : Type*}

def opera (op : α → α → α) : Num α → Num α → Num α
  | val a, val b => val (op a b)
  | ind f, val _ => ind f
  | val _, ind g => ind g
  | ind f, ind g => ind (junta f g)

instance [Add α] : Add (Num α) := ⟨opera (· + ·)⟩
instance [Mul α] : Mul (Num α) := ⟨opera (· * ·)⟩

def div [Zero α] [Div α] [DecidableEq α] : Num α → Num α → Num α
  | val a, val b =>
      if b = 0 then (if a = 0 then ind .zeroSobreZero else ind .polo) else val (a / b)
  | ind f, val _ => ind f
  | val _, ind g => ind g
  | ind f, ind g => ind (junta f g)

/-- Um valor determinado nunca e igual a uma constante indeterminada. -/
theorem val_ne_ind (a : α) (f : Forma) : (val a : Num α) ≠ ind f := nofun

/-- Constantes de formas diferentes sao diferentes. -/
theorem ind_inj {f g : Forma} (h : (ind f : Num α) = ind g) : f = g := by
  injection h

theorem add_comm' [AddCommMonoid α] (x y : Num α) : x + y = y + x := by
  cases x <;> cases y <;> show opera _ _ _ = opera _ _ _ <;>
    simp [opera, add_comm, junta_comm]

theorem add_assoc' [AddCommMonoid α] (x y z : Num α) : x + y + z = x + (y + z) := by
  cases x <;> cases y <;> cases z <;>
    show opera _ (opera _ _ _) _ = opera _ _ (opera _ _ _) <;>
    simp [opera, add_assoc, junta_assoc]

/-- `0 * I ≠ 0`: por isso a estrutura nao e um anel. -/
theorem zero_mul_ind [MulZeroClass α] (f : Forma) :
    (val 0 : Num α) * ind f = ind f := rfl

theorem zero_div_zero [Zero α] [Div α] [DecidableEq α] :
    div (val 0 : Num α) (val 0) = ind .zeroSobreZero := by
  simp [div]

end Num
end IndetFamilia
