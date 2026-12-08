import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regra de transferência do CLOSURE (NÃO compilado)

Passar uma rota por outro conjunto numérico só a fecha se houver (1) uma aplicação `ι : A → B`,
(2) um lema que leve o enunciado de `A` para `B` e (3) a demonstração em `B`.
Os dois primeiros teoremas dizem isso; os dois últimos mostram extensões que NÃO podem fechar Beal.
-/

namespace ATK.Closure

/-- Inexistência desce: se não há testemunha em `B`, não há em `A`. -/
theorem inexistencia_desce {A B : Type} (ι : A → B) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a, P a → Q (ι a)) (hB : ¬ ∃ b, Q b) : ¬ ∃ a, P a :=
  fun ⟨a, ha⟩ => hB ⟨ι a, h a ha⟩

/-- Enunciado universal desce. -/
theorem universal_desce {A B : Type} (ι : A → B) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a, Q (ι a) → P a) (hB : ∀ b, Q b) : ∀ a, P a :=
  fun a => h a (hB (ι a))

/-- Em todo módulo `m` a equação de Beal tem a solução `(1, 0, 1)`: congruência sozinha não exclui. -/
theorem congruencia_nao_exclui (x y z m : ℕ) (hy : 0 < y) :
    (1 ^ x + 0 ^ y) % m = 1 ^ z % m := by
  rw [one_pow, one_pow, zero_pow hy.ne', add_zero]

/-- Nos reais positivos sempre existe `c`: a extensão para `ℝ` não exclui. -/
theorem reais_nao_excluem (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y z : ℕ) (hz : z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c ^ z = a ^ x + b ^ y := by
  have hs : 0 < a ^ x + b ^ y := add_pos (pow_pos ha x) (pow_pos hb y)
  exact ⟨(a ^ x + b ^ y) ^ ((z : ℝ)⁻¹), Real.rpow_pos_of_pos hs _,
    Real.rpow_inv_natCast_pow hs.le hz⟩

end ATK.Closure

#print axioms ATK.Closure.inexistencia_desce
#print axioms ATK.Closure.universal_desce
#print axioms ATK.Closure.congruencia_nao_exclui
#print axioms ATK.Closure.reais_nao_excluem
