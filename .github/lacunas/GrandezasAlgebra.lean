/-
  Parte algebrica de Grandezas.lean, com imports minimos. NAO COMPILADO.
  Feito para maquina pequena sem o cache do Mathlib:
    lake build Mathlib.Algebra.Field.Basic Mathlib.Algebra.Order.Group.Defs Mathlib.Order.Max
    lake env lean GrandezasAlgebra.lean
  Classe: ferramenta.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.Max

open scoped Classical

namespace SemZero

section Algebra

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]

def soma (p q : Γ × K) : Γ × K :=
  if p.1 < q.1 then p else if q.1 < p.1 then q else (p.1, p.2 + q.2)

def prod (p q : Γ × K) : Γ × K := (p.1 + q.1, p.2 * q.2)

theorem sl {a b : Γ} (h : a < b) (c d : K) : soma (a, c) (b, d) = (a, c) := by
  simp [soma, h]

theorem sg {a b : Γ} (h : b < a) (c d : K) : soma (a, c) (b, d) = (b, d) := by
  simp [soma, h, lt_asymm h]

theorem se (a : Γ) (c d : K) : soma (a, c) (a, d) = (a, c + d) := by
  simp [soma]

theorem pm (a b : Γ) (c d : K) : prod (a, c) (b, d) = (a + b, c * d) := rfl

theorem soma_comm (p q : Γ × K) : soma p q = soma q p := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [sl h, sg h]
  · simp only [se, add_comm]
  · simp only [sl h, sg h]

theorem soma_assoc (p q r : Γ × K) : soma (soma p q) r = soma p (soma q r) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  obtain ⟨e, f⟩ := r
  rcases lt_trichotomy a b with h1 | rfl | h1
  · rcases lt_trichotomy b e with h2 | rfl | h2
    · simp only [sl h1, sl h2, sl (h1.trans h2)]
    · simp only [sl h1, se]
    · simp only [sl h1, sg h2]
  · rcases lt_trichotomy a e with h2 | rfl | h2
    · simp only [se, sl h2]
    · simp only [se, add_assoc]
    · simp only [se, sg h2]
  · rcases lt_trichotomy b e with h2 | rfl | h2
    · simp only [sg h1, sl h2]
    · simp only [sg h1, se]
    · simp only [sg h1, sg h2, sg (h2.trans h1)]

theorem prod_comm' (p q : Γ × K) : prod p q = prod q p := by
  simp [prod, add_comm, mul_comm]

theorem prod_assoc' (p q r : Γ × K) : prod (prod p q) r = prod p (prod q r) := by
  simp [prod, add_assoc, mul_assoc]

theorem distributiva [IsOrderedAddMonoid Γ] (p q r : Γ × K) :
    prod p (soma q r) = soma (prod p q) (prod p r) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  obtain ⟨e, f⟩ := r
  rcases lt_trichotomy b e with h | rfl | h
  · have h' : a + b < a + e := (add_lt_add_iff_left a).mpr h
    simp only [sl h, pm, sl h']
  · simp only [se, pm, mul_add]
  · have h' : a + e < a + b := (add_lt_add_iff_left a).mpr h
    simp only [sg h, pm, sg h']

/-! ### Com o valor `livre` (absorvente) -/

abbrev G (K Γ : Type*) := Option (Γ × K)

def termo (c : K) (o : Γ) : G K Γ := some (o, c)
def resto (o : Γ) : G K Γ := some (o, 0)
def livre : G K Γ := none

def mais : G K Γ → G K Γ → G K Γ
  | some p, some q => some (soma p q)
  | _, _ => none

def vezes : G K Γ → G K Γ → G K Γ
  | some p, some q => some (prod p q)
  | _, _ => none

def oposto : G K Γ → G K Γ
  | some (a, c) => some (a, -c)
  | none => none

noncomputable def inverso : G K Γ → G K Γ
  | some (a, c) => if c = 0 then none else some (-a, c⁻¹)
  | none => none

theorem mais_comm (x y : G K Γ) : mais x y = mais y x := by
  cases x <;> cases y <;> simp [mais, soma_comm]

theorem mais_assoc (x y z : G K Γ) : mais (mais x y) z = mais x (mais y z) := by
  cases x <;> cases y <;> cases z <;> simp [mais, soma_assoc]

theorem vezes_comm (x y : G K Γ) : vezes x y = vezes y x := by
  cases x <;> cases y <;> simp [vezes, prod_comm']

theorem vezes_assoc (x y z : G K Γ) : vezes (vezes x y) z = vezes x (vezes y z) := by
  cases x <;> cases y <;> cases z <;> simp [vezes, prod_assoc']

theorem vezes_mais [IsOrderedAddMonoid Γ] (x y z : G K Γ) :
    vezes x (mais y z) = mais (vezes x y) (vezes x z) := by
  cases x <;> cases y <;> cases z <;> simp [mais, vezes, distributiva]

/-- Todo termo (c ≠ 0) tem inverso. -/
theorem vezes_inverso {c : K} (hc : c ≠ 0) (a : Γ) :
    vezes (termo c a) (inverso (termo c a)) = termo 1 0 := by
  simp [vezes, inverso, termo, prod, hc]

/-- `0/0` entre dois termos fica determinado. -/
theorem quociente (c : K) {d : K} (hd : d ≠ 0) (a b : Γ) :
    vezes (termo c a) (inverso (termo d b)) = termo (c * d⁻¹) (a - b) := by
  simp [vezes, inverso, termo, prod, hd, sub_eq_add_neg]

/-- O cancelamento produz um resto, nunca um numero zero. -/
theorem cancela (c : K) (a : Γ) : mais (termo c a) (oposto (termo c a)) = resto a := by
  simp [mais, oposto, termo, resto, se]

/-- **Nao existe elemento neutro da soma**, porque nao existe ordem maxima. -/
theorem sem_neutro [NoMaxOrder Γ] : ¬ ∃ z : G K Γ, ∀ x, mais x z = x := by
  rintro ⟨z, hz⟩
  cases z with
  | none =>
    have h := hz (some (0, 0))
    simp [mais] at h
  | some p =>
    obtain ⟨b, d⟩ := p
    obtain ⟨b', hb⟩ := exists_gt b
    have h := hz (some (b', 0))
    simp only [mais, sg hb, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 hb.ne

end Algebra

end SemZero

#print axioms SemZero.mais_assoc
#print axioms SemZero.vezes_mais
#print axioms SemZero.sem_neutro
