/-
  SPDX-License-Identifier: CC0-1.0
MCNF: estados, nulos tipados, vetores de familias e derivacoes.
Lean 4 puro (sem Mathlib), sem `axiom` e sem `sorry`.
Classe: ferramenta (algebra conhecida). Nao demonstra nenhum produtor.
-/
namespace MCNF

inductive Estado | verdadeiro | falso | indeterminado
  deriving DecidableEq, Repr

namespace Estado
def nao : Estado → Estado
  | verdadeiro => falso
  | falso => verdadeiro
  | indeterminado => indeterminado

def conj : Estado → Estado → Estado
  | falso, _ => falso
  | _, falso => falso
  | verdadeiro, verdadeiro => verdadeiro
  | _, _ => indeterminado

def disj : Estado → Estado → Estado
  | verdadeiro, _ => verdadeiro
  | _, verdadeiro => verdadeiro
  | falso, falso => falso
  | _, _ => indeterminado

theorem conj_comm (a b : Estado) : conj a b = conj b a := by
  cases a <;> cases b <;> rfl
theorem conj_assoc (a b c : Estado) : conj (conj a b) c = conj a (conj b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem nao_nao (a : Estado) : nao (nao a) = a := by
  cases a <;> rfl
theorem de_morgan (a b : Estado) : nao (conj a b) = disj (nao a) (nao b) := by
  cases a <;> cases b <;> rfl
theorem conj_verdadeiro (a b : Estado) :
    conj a b = verdadeiro ↔ a = verdadeiro ∧ b = verdadeiro := by
  cases a <;> cases b <;> simp [conj]

def todos (l : List Estado) : Estado := l.foldr conj verdadeiro

theorem todos_verdadeiro (l : List Estado) :
    todos l = verdadeiro ↔ ∀ x ∈ l, x = verdadeiro := by
  induction l with
  | nil => simp [todos]
  | cons a l ih =>
    have h : todos (a :: l) = conj a (todos l) := rfl
    rw [h, conj_verdadeiro, ih, List.forall_mem_cons]
end Estado

/-! ## Nulos tipados: a causa nunca e apagada -/

inductive Nulo
  | arquivoAusente | naoAvaliado | semFerramenta | semRegistro
  | provaPendente | modeloPendente | valorNaoCalculado
  deriving DecidableEq, Repr

inductive Talvez (α : Type) | valor (a : α) | nulo (causas : List Nulo)

namespace Talvez
variable {α : Type}

def junta (op : α → α → α) : Talvez α → Talvez α → Talvez α
  | valor a, valor b => valor (op a b)
  | nulo x, valor _ => nulo x
  | valor _, nulo y => nulo y
  | nulo x, nulo y => nulo (x ++ y)

theorem junta_assoc (op : α → α → α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (x y z : Talvez α) : junta op (junta op x y) z = junta op x (junta op y z) := by
  cases x <;> cases y <;> cases z <;> simp [junta, assoc, List.append_assoc]

/-- O `null` comum: esquece a causa. -/
def esquecer : Talvez α → Option α
  | valor a => some a
  | nulo _ => none

/-- Causas diferentes viram o mesmo `none`: a informacao se perde. -/
theorem esquecer_nao_injetiva :
    esquecer (nulo [.arquivoAusente] : Talvez α) = esquecer (nulo [.provaPendente]) ∧
    (nulo [.arquivoAusente] : Talvez α) ≠ nulo [.provaPendente] := by
  refine ⟨rfl, ?_⟩
  intro h
  injection h with h'
  exact absurd h' (by decide)
end Talvez

/-! ## Vetores das familias e derivacoes -/

def Vetor (n : Nat) := Fin n → Int

namespace Vetor
variable {n : Nat}
def zero : Vetor n := fun _ => 0
def soma (a b : Vetor n) : Vetor n := fun k => a k + b k
def prod (a b : Vetor n) : Vetor n := fun k => a k * b k
def base (i : Fin n) : Vetor n := fun k => if i = k then 1 else 0

theorem base_idem (i : Fin n) : prod (base i) (base i) = base i := by
  funext k
  by_cases h : i = k <;> simp [prod, base, h]

theorem base_ortogonal (i j : Fin n) (hij : i ≠ j) : prod (base i) (base j) = zero := by
  funext k
  by_cases h : i = k
  · have hj : j ≠ k := fun hj => hij (h.trans hj.symm)
    simp [prod, base, zero, hj]
  · simp [prod, base, zero, h]

/-- Toda operacao que obedece Leibniz anula as constantes de base. -/
theorem derivada_base (d : Vetor n → Vetor n)
    (leibniz : ∀ a b, d (prod a b) = soma (prod (d a) b) (prod a (d b)))
    (i : Fin n) : d (base i) = zero := by
  funext k
  have h := congrFun (leibniz (base i) (base i)) k
  rw [base_idem] at h
  simp only [soma, prod] at h
  show d (base i) k = 0
  by_cases hik : i = k
  · have h1 : base i k = 1 := by simp [base, hik]
    rw [h1, Int.mul_one, Int.one_mul] at h
    omega
  · have h0 : base i k = 0 := by simp [base, hik]
    rw [h0, Int.mul_zero, Int.zero_mul] at h
    omega
end Vetor

/-! ## OPEN_MATH calculado -/

def openMath (l : List Estado) : Bool := decide (Estado.todos l ≠ .verdadeiro)

theorem openMath_false_iff (l : List Estado) :
    openMath l = false ↔ ∀ x ∈ l, x = .verdadeiro := by
  simp [openMath, Estado.todos_verdadeiro]

/-- Estado registrado hoje: sete linhas sem portao certificado. -/
def estadoAtual : List Estado := List.replicate 7 .indeterminado

theorem openMath_atual : openMath estadoAtual = true := by decide

end MCNF

#print axioms MCNF.Estado.todos_verdadeiro
#print axioms MCNF.Talvez.junta_assoc
#print axioms MCNF.Talvez.esquecer_nao_injetiva
#print axioms MCNF.Vetor.derivada_base
#print axioms MCNF.openMath_false_iff
#print axioms MCNF.openMath_atual
