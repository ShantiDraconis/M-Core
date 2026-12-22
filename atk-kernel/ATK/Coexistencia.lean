import ATK.ClosureLinks

/-!
# Estrutura universal de coexistência

Para cada problema, um núcleo compartilhado e duas polaridades que investigam o mesmo objeto:

  𝔆ᵢ = (Eᵢ, Oᵢ, Rᵢ, Wᵢ⁺, Wᵢ⁻)

* `E`  : o tipo do objeto compartilhado (curvas, variedades, dados iniciais, algoritmos, ênuplas…);
* `O`  : o espaço de obstruções, como predicado em `E` (o resíduo `R` é a proposição `∃ x, O x`);
* `W⁺` : testemunha de prova, uma demonstração **nomeada** de `Oᵢ = ∅`;
* `W⁻` : testemunha de refutação, um objeto **explícito** `x` com `O x`.

`FinalRootMath = ∏ᵢ 𝔆ᵢ` resolvido é uma família `(i : Fin 7) → Resolvida (𝔆 i)` de testemunhas de dados.

**A estrutura organiza; não fecha nada.** `Oᵢ = ∅ ∨ Oᵢ ≠ ∅` vale por terceiro excluído
(`classico_decide`), e por isso `Nonempty (Outcome (Prova C))` sai de graça (`outcome_classico`), como já
acontecia com `ATK.ClosureLinks.Outcome`. Só conta uma `Resolvida` construída: uma prova nomeada de `Oᵢ = ∅`
ou uma testemunha explícita em `Oᵢ`. A fidelidade de cada `Oᵢ` ao problema é uma obrigação própria
(registro/COEXISTENCIA.json), não decorre desta estrutura.
-/

namespace ATK.Coexistencia

open ATK.ClosureLinks

universe u

/-- 𝔆 = (E, O): núcleo compartilhado `E` e espaço de obstruções `O` (o resíduo é `∃ x, O x`). -/
structure Coexistencia where
  E : Type u
  O : E → Prop

variable (C : Coexistencia.{u})

/-- Polaridade de prova: o espaço de obstruções é vazio. -/
def Prova : Prop := ∀ x : C.E, ¬ C.O x

/-- Polaridade de refutação: o espaço de obstruções tem um elemento. -/
def Refutacao : Prop := ∃ x : C.E, C.O x

/-- W⁺: prova de `O = ∅` (dado proposicional, nomeado por quem o constrói). -/
abbrev TestemunhaProva : Prop := Prova C

/-- W⁻: um objeto explícito com a obstrução (dado, não só existência). -/
structure TestemunhaRefutacao where
  x : C.E
  obstrucao : C.O x

/-- 𝔆 resolvido: W⁺ ou W⁻, como dado. -/
inductive Resolvida : Type u
  | prova : TestemunhaProva C → Resolvida
  | refutacao : TestemunhaRefutacao C → Resolvida

variable {C}

/-- As polaridades se excluem: nunca as duas. -/
theorem exclusao (hp : Prova C) (hr : Refutacao C) : False :=
  let ⟨x, hx⟩ := hr
  hp x hx

/-- Uma testemunha explícita refuta a polaridade de prova. -/
theorem testemunha_refuta (w : TestemunhaRefutacao C) : ¬ Prova C :=
  fun hp => hp w.x w.obstrucao

/-- 𝔆 resolvido dá o `Outcome` da polaridade de prova (para `TerminalWitness`). -/
def Resolvida.outcome : Resolvida C → Outcome (Prova C)
  | .prova h => .proved h
  | .refutacao w => .refuted (testemunha_refuta w)

/-- Terceiro excluído: `O = ∅ ∨ O ≠ ∅` é sempre verdadeiro classicamente; não resolve o problema. -/
theorem classico_decide : Prova C ∨ Refutacao C :=
  match Classical.em (Refutacao C) with
  | .inl h => .inr h
  | .inr h => .inl (fun x hx => h ⟨x, hx⟩)

/-- Por isso o `Outcome` existe classicamente sem informação nenhuma: `Nonempty` não é resolução. -/
theorem outcome_classico : Nonempty (Outcome (Prova C)) :=
  match classico_decide (C := C) with
  | .inl h => ⟨.proved h⟩
  | .inr h => ⟨.refuted (fun hp => exclusao hp h)⟩

/-- FINAL_ROOT_MATH = ∏ᵢ 𝔆ᵢ, como família de resoluções construídas. -/
def FinalRootMath (C : Fin 7 → Coexistencia.{u}) : Type u := (i : Fin 7) → Resolvida (C i)

/-- Cada FINAL_ROOT_MATH construído é uma testemunha terminal de `ATK.ClosureLinks`. -/
def FinalRootMath.terminal {C : Fin 7 → Coexistencia.{u}} (r : FinalRootMath C) :
    TerminalWitness (fun i => Prova (C i)) :=
  fun i => (r i).outcome

/-- O mesmo aviso no produto: `Nonempty` de cada fator vem do terceiro excluído. -/
theorem final_classico (C : Fin 7 → Coexistencia.{u}) : ∀ i, Nonempty (Outcome (Prova (C i))) :=
  fun _ => outcome_classico

/-- Coexistência a partir de um enunciado `P` já formalizado: `E` trivial, `O` = refutações de `P`.
Fiel por construção ao enunciado, mas o espaço de obstruções não tem estrutura matemática própria:
é o ponto de partida quando o `Oᵢ` concreto (classes, curvas, dados) ainda não está em Lean. -/
def deEnunciado (P : Prop) : Coexistencia.{u} where
  E := PUnit
  O _ := ¬ P

theorem prova_deEnunciado_iff (P : Prop) : Prova (deEnunciado.{u} P) ↔ P :=
  ⟨fun h => Classical.byContradiction (h PUnit.unit), fun h _ hn => hn h⟩

/-- Coexistência a partir de um enunciado `∀ x, A x → Q x`: `E` = objetos admissíveis, `O` = os que falham `Q`.
É a forma de Navier–Stokes (dados admissíveis que explodem) e de Yang–Mills (grupos sem lacuna). -/
def deForall {α : Type u} (A Q : α → Prop) : Coexistencia.{u} where
  E := {x : α // A x}
  O x := ¬ Q x.1

theorem prova_deForall_iff {α : Type u} (A Q : α → Prop) :
    Prova (deForall A Q) ↔ ∀ x, A x → Q x :=
  ⟨fun h x hx => Classical.byContradiction (h ⟨x, hx⟩), fun h x hn => hn (h x.1 x.2)⟩

/-! ## Beal: o espaço de obstruções concreto

𝓑 = { (A, B, C, x, y, z) : Aˣ + Bʸ = Cᶻ, gcd(A, B, C) = 1, x, y, z > 2, A, B, C > 0 }. -/

/-- Uma ênupla de Beal. -/
structure EnuplaBeal where
  A : Nat
  B : Nat
  C : Nat
  x : Nat
  y : Nat
  z : Nat

/-- 𝓑: contraexemplo primitivo (gcd 1) com expoentes > 2. -/
def ObstrucaoBeal (t : EnuplaBeal) : Prop :=
  0 < t.A ∧ 0 < t.B ∧ 0 < t.C ∧ 2 < t.x ∧ 2 < t.y ∧ 2 < t.z ∧
    t.A ^ t.x + t.B ^ t.y = t.C ^ t.z ∧ Nat.gcd t.A (Nat.gcd t.B t.C) = 1

def beal : Coexistencia.{0} := ⟨EnuplaBeal, ObstrucaoBeal⟩

/-- Prova de Beal = 𝓑 = ∅, na forma gcd de `ATK.Conditional.Beal.GCDLowerBound` (sem primos). -/
theorem beal_prova_iff :
    Prova beal ↔ ∀ A B C x y z : Nat, 0 < A → 0 < B → 0 < C → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → 1 < Nat.gcd A (Nat.gcd B C) := by
  constructor
  · intro h A B C x y z hA hB hC hx hy hz he
    have hpos : 0 < Nat.gcd A (Nat.gcd B C) := Nat.gcd_pos_of_pos_left _ hA
    have hne : Nat.gcd A (Nat.gcd B C) ≠ 1 := fun hg => h ⟨A, B, C, x, y, z⟩ ⟨hA, hB, hC, hx, hy, hz, he, hg⟩
    omega
  · intro h t ⟨hA, hB, hC, hx, hy, hz, he, hg⟩
    have := h t.A t.B t.C t.x t.y t.z hA hB hC hx hy hz he
    omega

end ATK.Coexistencia

#print axioms ATK.Coexistencia.exclusao
#print axioms ATK.Coexistencia.testemunha_refuta
#print axioms ATK.Coexistencia.Resolvida.outcome
#print axioms ATK.Coexistencia.FinalRootMath.terminal
#print axioms ATK.Coexistencia.classico_decide
#print axioms ATK.Coexistencia.outcome_classico
#print axioms ATK.Coexistencia.prova_deEnunciado_iff
#print axioms ATK.Coexistencia.prova_deForall_iff
#print axioms ATK.Coexistencia.beal_prova_iff
