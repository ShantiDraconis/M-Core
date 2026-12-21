/-
  ShantiDraconis · Pontos exatos (0 = 1, 2 = 1, ∞ = 0, …) como constantes próprias.

  Cada "a = b" é um elemento P(a, b) de um tipo novo, e NÃO a afirmação a = b sobre os números.
  Assim o núcleo rígido continua íntegro: ter o ponto P(0, 1) não torna 0 = 1 demonstrável.
  Um ponto só ganha valor quando uma lei (operador parcial) com prova o resolve; sem lei, fica não
  resolvido (no registro: PARAMETER_UNRESOLVED, Falta parametrizada).

  Só núcleo do Lean (sem Mathlib), sem `axiom`, sem `sorry`. Compila com `lean ATK/PontoExato.lean`.
  Este arquivo é ele mesmo o modelo: todas as leis abaixo são teoremas, então a teoria dos pontos
  exatos é consistente relativamente ao Lean.

  Valores: inteiros e ∞ (o caso racional, com `WithTop ℚ` da Mathlib, segue o mesmo molde).
-/

namespace ATK.PontoExato

/-- Valor de uma coordenada: inteiro finito ou ∞. -/
inductive Valor where
  | fin (n : Int)
  | inf
  deriving DecidableEq, Repr

/-- O ponto exato `a = b`, como objeto. -/
structure Ponto where
  a : Valor
  b : Valor
  deriving DecidableEq, Repr

def P (a b : Valor) : Ponto := ⟨a, b⟩

def zeroUm : Ponto := P (.fin 0) (.fin 1)
def doisUm : Ponto := P (.fin 2) (.fin 1)
def infZero : Ponto := P .inf (.fin 0)

/-! ## 1. Não colapsa -/

/-- Pontos diferentes são objetos diferentes. -/
theorem zeroUm_ne_doisUm : zeroUm ≠ doisUm := by decide

theorem zeroUm_ne_infZero : zeroUm ≠ infZero := by decide

/-- O ponto `0 = 1` existe, e mesmo assim `0 = 1` continua falso nos inteiros. -/
theorem nucleo_intacto : (∃ p : Ponto, p = zeroUm) ∧ (0 : Int) ≠ 1 := ⟨⟨zeroUm, rfl⟩, by decide⟩

/-- `P` é injetiva: o ponto guarda exatamente o par que o define. -/
theorem P_inj {a b c d : Valor} (h : P a b = P c d) : a = c ∧ b = d := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## 2. O eixo: onde os dois lados coincidem -/

/-- No eixo, o ponto é `a = a`. Fora do eixo está o atrito. -/
def eixo (p : Ponto) : Bool := p.a == p.b

theorem eixo_iff (p : Ponto) : eixo p = true ↔ p.a = p.b := by
  unfold eixo; exact beq_iff_eq

theorem zeroUm_fora_do_eixo : eixo zeroUm = false := by decide
theorem infZero_fora_do_eixo : eixo infZero = false := by decide

/-! ## 3. Leis: operadores parciais que resolvem pontos -/

/-- Uma lei resolve alguns pontos e devolve o valor; `none` = esta lei não resolve este ponto. -/
structure Lei where
  nome : String
  resolve : Ponto → Option Valor

/-- Resolução por um conjunto de leis: a primeira lei que resolve. -/
def resolve (leis : List Lei) (p : Ponto) : Option Valor := leis.findSome? (fun l => l.resolve p)

/-- Sem nenhuma lei provada, nenhum ponto é resolvido: todos ficam não resolvidos. -/
theorem sem_leis_nao_resolve (p : Ponto) : resolve [] p = none := rfl

/-- Exemplo de lei com prova: a diagonal resolve `a = a` em `a`, e só ela. -/
def diagonal : Lei := ⟨"diagonal", fun p => if p.a = p.b then some p.a else none⟩

theorem diagonal_resolve_eixo (v : Valor) : resolve [diagonal] (P v v) = some v := by
  simp [resolve, diagonal, P, List.findSome?]

/-- A diagonal não resolve `∞ = 0`: ele permanece ponto exato não resolvido. -/
theorem infZero_nao_resolvido : resolve [diagonal] infZero = none := by decide

theorem zeroUm_nao_resolvido : resolve [diagonal] zeroUm = none := by decide

/-- Acrescentar uma lei nunca desfaz uma resolução anterior. -/
theorem resolve_monotono (ls : List Lei) (l : Lei) (p : Ponto) (v : Valor)
    (h : resolve ls p = some v) : resolve (ls ++ [l]) p = some v := by
  unfold resolve at *
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.cons_append, List.findSome?_cons] at *
    cases hx : l.resolve p <;> cases hy : x.resolve p <;> simp_all

end ATK.PontoExato

#print axioms ATK.PontoExato.nucleo_intacto
#print axioms ATK.PontoExato.zeroUm_ne_doisUm
#print axioms ATK.PontoExato.resolve_monotono
#print axioms ATK.PontoExato.infZero_nao_resolvido
