/-!
# LEGI-QC · hierarquia tipada 𝒰ₙ₊₁ = Map(𝒰ₙ, 𝒰ₙ) e o limite de Lawvere–Cantor

* `U X n`: o nível n da hierarquia (𝒰₀ = X, 𝒰₁ = operadores, 𝒰₂ = operadores de operadores, …).
* `lawvere`: se `f : A → (A → B)` é sobrejetora, todo `g : B → B` tem ponto fixo (raiz comum de
  Cantor, Gödel, Tarski e Turing: a fronteira "impossibilidades").
* `nenhum_nivel_contem_o_proximo`: se X tem dois elementos distintos, nenhum nível sobrejeta o
  seguinte. A hierarquia cresce estritamente; nenhum sistema contém a própria totalidade de operadores.

Só Lean 4 core, sem Mathlib, sem axiomas além de `propext`/`Classical.choice`/`Quot.sound`.
-/

namespace ATK.LEGI

/-- Nível n da hierarquia tipada sobre X. -/
def U (X : Type) : Nat → Type
  | 0 => X
  | n + 1 => U X n → U X n

/-- Teorema do ponto fixo de Lawvere (forma de tipos). -/
theorem lawvere {A B : Type} (f : A → A → B) (hf : Function.Surjective f) (g : B → B) :
    ∃ b, g b = b := by
  obtain ⟨x, hx⟩ := hf (fun a => g (f a a))
  exact ⟨f x x, (congrFun hx x).symm⟩

/-- Cantor para endofunções: com dois elementos distintos, `A` não sobrejeta `A → A`. -/
theorem cantor_endo {A : Type} (a b : A) (hab : a ≠ b) (f : A → A → A) :
    ¬ Function.Surjective f := by
  intro hf
  classical
  obtain ⟨y, hy⟩ := lawvere f hf (fun y => if y = a then b else a)
  by_cases h : y = a
  · rw [ite_eq_left h] at hy
    exact hab (h ▸ hy).symm
  · rw [ite_eq_right h] at hy
    exact h hy.symm

/-- Dois pontos distintos em cada nível, a partir de dois pontos distintos de X. -/
def pt {X : Type} (a b : X) : (n : Nat) → Bool → U X n
  | 0, true => a
  | 0, false => b
  | n + 1, c => fun _ => pt a b n c

theorem pt_ne {X : Type} (a b : X) (hab : a ≠ b) : ∀ n, pt a b n true ≠ pt a b n false
  | 0 => hab
  | n + 1 => fun h => pt_ne a b hab n (congrFun h (pt a b n true))

/-- **Nenhum nível contém o próximo.** -/
theorem nenhum_nivel_contem_o_proximo {X : Type} (a b : X) (hab : a ≠ b) (n : Nat)
    (f : U X n → U X (n + 1)) : ¬ Function.Surjective f :=
  cantor_endo (pt a b n true) (pt a b n false) (pt_ne a b hab n) f

/-- Exemplo: sobre `Bool`, para todo n, `𝒰ₙ` não sobrejeta `𝒰ₙ₊₁`. -/
theorem bool_tower (n : Nat) (f : U Bool n → U Bool (n + 1)) : ¬ Function.Surjective f :=
  nenhum_nivel_contem_o_proximo true false (by decide) n f

end ATK.LEGI

#print axioms ATK.LEGI.lawvere
#print axioms ATK.LEGI.cantor_endo
#print axioms ATK.LEGI.nenhum_nivel_contem_o_proximo
#print axioms ATK.LEGI.bool_tower
