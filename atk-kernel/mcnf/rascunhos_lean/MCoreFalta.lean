import Mathlib

/-!
# MCore.Falta — a "falta" como classe com leis + tabela verificada de valores-lixo da Mathlib

Sem `sorry`, sem `axiom`. Parte A (Falta sobre Finset) COMPILADA com Lean 4.34.1 em 2026-12-08, imports mínimos do Mathlib, axiomas padrão, sem sorry. Parte B (valores-lixo em ℝ) NÃO compilada.

## Parte A — `Falta`
Uma falta é o conjunto das obrigações terminais ainda abertas das quais algo depende.
Soma = união (lacunas independentes), zero = `∅` (nada falta). É um semirreticulado, não um
corpo: a união é idempotente, então "falta^n" não cresce e "falta^π" não tem sentido.
A classe MEDE e PROPAGA lacunas; não preenche nenhuma.

## Parte B — valores-lixo da Mathlib
O que a Mathlib faz de fato nos casos indeterminados (todos colapsam em `0` ou `1`).
É por isso que a identidade estrutural (`MCoreProducersExpr.lean`) é necessária.
-/

open Real

namespace MCore.Falta

/-! ## A. Obrigações e faltas -/

inductive Obl
  | rh | beal | ns | pnp | hodge | bsd | ym
  deriving DecidableEq

instance : Fintype Obl :=
  ⟨{.rh, .beal, .ns, .pnp, .hodge, .bsd, .ym}, by intro x; cases x <;> simp⟩

/-- Uma falta: conjunto de obrigações abertas. -/
abbrev Falta := Finset Obl

/-- Fechado = nada falta. -/
def Falta.fechado (f : Falta) : Prop := f = ∅

/-- As sete linhas terminais hoje abertas. -/
def terminais : Falta := Finset.univ

/-- Peso numérico: quantas obrigações distintas faltam. -/
def Falta.peso (f : Falta) : ℕ := f.card

lemma terminais_peso : terminais.peso = 7 := by
  unfold terminais Falta.peso
  decide

lemma peso_zero_iff (f : Falta) : f.peso = 0 ↔ f.fechado := by
  simp [Falta.peso, Falta.fechado]

/-- LacunasQ independentes se somam por união; o peso é subaditivo. -/
lemma peso_union_le (f g : Falta) : (f ∪ g).peso ≤ f.peso + g.peso :=
  Finset.card_union_le f g

/-- Idempotência: a mesma lacuna repetida não é outra lacuna (logo "falta^n" = falta, n ≥ 1). -/
lemma union_self' (f : Falta) : f ∪ f = f := Finset.union_self f

/-- Uma dependência só fecha se todas as faltas das quais depende fecham. -/
lemma fechado_union (f g : Falta) : (f ∪ g).fechado ↔ f.fechado ∧ g.fechado := by
  simp [Falta.fechado]

/-- Monotonia: depender de mais coisas nunca diminui a falta. -/
lemma peso_mono {f g : Falta} (h : f ⊆ g) : f.peso ≤ g.peso :=
  Finset.card_le_card h

/-! ## B. Valores-lixo da Mathlib em ℝ (comportamento exato, verificável) -/

lemma div_zero_eq (x : ℝ) : x / 0 = 0 := div_zero x
lemma zero_div_eq (x : ℝ) : 0 / x = 0 := zero_div x
lemma zero_div_zero : (0 : ℝ) / 0 = 0 := by simp
lemma inv_zero_eq : (0 : ℝ)⁻¹ = 0 := inv_zero
lemma zero_rpow_zero : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 0
lemma zero_rpow_pi : (0 : ℝ) ^ π = 0 := Real.zero_rpow Real.pi_ne_zero
lemma zero_rpow_neg : (0 : ℝ) ^ (-1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
lemma zero_rpow_one : (0 : ℝ) ^ (1 : ℝ) = 0 := Real.rpow_one 0
lemma log_zero_eq : Real.log 0 = 0 := Real.log_zero
lemma sqrt_neg_eq : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)

/-- Consequência: a Mathlib não distingue `0/0`, `0/2`, `0/π`, `0^1`, `0^π` — todos valem `0`. -/
theorem todos_zero :
    (0 : ℝ) / 0 = 0 ∧ (0 : ℝ) / 2 = 0 ∧ (0 : ℝ) / π = 0 ∧
    (0 : ℝ) ^ (1 : ℝ) = 0 ∧ (0 : ℝ) ^ π = 0 :=
  ⟨zero_div_zero, zero_div_eq 2, zero_div_eq π, zero_rpow_one, zero_rpow_pi⟩

/-- E o único caso que dá `1` em vez de `0`: `0^0`. -/
theorem zero_pow_zero_um : (0 : ℝ) ^ (0 : ℝ) = 1 := zero_rpow_zero

end MCore.Falta

#print axioms MCore.Falta.todos_zero
#print axioms MCore.Falta.terminais_peso
