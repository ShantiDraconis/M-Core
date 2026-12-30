import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import ATK.BealDarmonMerel

/-!
# Produtor B8 (Darmon–Merel): casos que a Mathlib já fecha (30/12/2026)

`DarmonMerel = DarmonMerelSq ∧ DarmonMerelCube`. Aqui provamos, sem hipótese e sem
coprimalidade, as partes cujos expoentes a Mathlib cobre:

* `Aⁿ + Bⁿ ≠ C²` quando `4 ∣ n` (de `not_fermat_42`, Fermat para `x⁴ + y⁴ = z²`);
* `Aⁿ + Bⁿ ≠ C³` quando `3 ∣ n` (de `fermatLastTheoremThree`).

O que fica de `DarmonMerel` é a obrigação residual: `DarmonMerelSq` para `n ≥ 5` com `4 ∤ n`
e `DarmonMerelCube` para `n ≥ 4` com `3 ∤ n`. Isto não fecha B8.
-/

namespace ATK.DarmonMerelParcial

/-- Parte quadrada para expoentes múltiplos de 4. -/
theorem dm_sq_mult4 (n A B C : ℕ) (hn : 4 ∣ n) (hA : 0 < A) (hB : 0 < B) :
    A ^ n + B ^ n ≠ C ^ 2 := by
  obtain ⟨k, rfl⟩ := hn
  intro h
  have hz : ((A : ℤ) ^ k) ^ 4 + ((B : ℤ) ^ k) ^ 4 = (C : ℤ) ^ 2 := by
    have h' : ((A ^ (4 * k) + B ^ (4 * k) : ℕ) : ℤ) = ((C ^ 2 : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    rw [← pow_mul, ← pow_mul, mul_comm k 4]
    exact h'
  exact not_fermat_42 (pow_ne_zero _ (by exact_mod_cast hA.ne'))
    (pow_ne_zero _ (by exact_mod_cast hB.ne')) hz

/-- Parte cúbica para expoentes múltiplos de 3. -/
theorem dm_cube_mult3 (n A B C : ℕ) (hn : 3 ∣ n) (hA : 0 < A) (hB : 0 < B) :
    A ^ n + B ^ n ≠ C ^ 3 := by
  obtain ⟨k, rfl⟩ := hn
  intro h
  have hpos : 0 < A ^ (3 * k) + B ^ (3 * k) :=
    lt_of_lt_of_le (pow_pos hA _) (Nat.le_add_right _ _)
  have hC : C ≠ 0 := by
    rintro rfl
    rw [h] at hpos
    simp at hpos
  apply fermatLastTheoremThree (A ^ k) (B ^ k) C (pow_ne_zero _ hA.ne') (pow_ne_zero _ hB.ne') hC
  rw [← pow_mul, ← pow_mul, mul_comm k 3]
  exact h

/-- `DarmonMerelSq` restrita a `4 ∣ n`. -/
theorem darmonMerelSq_mult4 :
    ∀ n A B C : ℕ, 4 ≤ n → 4 ∣ n → 0 < A → 0 < B → Nat.Coprime A B → A ^ n + B ^ n ≠ C ^ 2 :=
  fun n A B C _ hn hA hB _ => dm_sq_mult4 n A B C hn hA hB

/-- `DarmonMerelCube` restrita a `3 ∣ n`. -/
theorem darmonMerelCube_mult3 :
    ∀ n A B C : ℕ, 3 ≤ n → 3 ∣ n → 0 < A → 0 < B → Nat.Coprime A B → A ^ n + B ^ n ≠ C ^ 3 :=
  fun n A B C _ hn hA hB _ => dm_cube_mult3 n A B C hn hA hB

/-- O que resta de `DarmonMerel`, já sem os casos provados. -/
def DarmonMerelResidual : Prop :=
  (∀ n A B C : ℕ, 4 ≤ n → ¬ 4 ∣ n → 0 < A → 0 < B → Nat.Coprime A B → A ^ n + B ^ n ≠ C ^ 2) ∧
  (∀ n A B C : ℕ, 3 ≤ n → ¬ 3 ∣ n → 0 < A → 0 < B → Nat.Coprime A B → A ^ n + B ^ n ≠ C ^ 3)

/-- Redução exata: `DarmonMerel ↔ DarmonMerelResidual`. -/
theorem darmonMerel_iff_residual :
    ATK.BealDarmonMerel.DarmonMerel ↔ DarmonMerelResidual := by
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨fun n A B C h4 _ hA hB hAB => hs n A B C h4 hA hB hAB,
      fun n A B C h3 _ hA hB hAB => hc n A B C h3 hA hB hAB⟩
  · rintro ⟨hs, hc⟩
    refine ⟨fun n A B C h4 hA hB hAB => ?_, fun n A B C h3 hA hB hAB => ?_⟩
    · by_cases hd : 4 ∣ n
      · exact dm_sq_mult4 n A B C hd hA hB
      · exact hs n A B C h4 hd hA hB hAB
    · by_cases hd : 3 ∣ n
      · exact dm_cube_mult3 n A B C hd hA hB
      · exact hc n A B C h3 hd hA hB hAB

end ATK.DarmonMerelParcial

#print axioms ATK.DarmonMerelParcial.dm_sq_mult4
#print axioms ATK.DarmonMerelParcial.dm_cube_mult3
#print axioms ATK.DarmonMerelParcial.darmonMerel_iff_residual
