import ATK.BealCompleto
import ATK.BealReduction

/-!
# ATK — Confronto do residual de Beal com a literatura (não compilado)

Reduz `ExclusaoResidualFinal` com duas famílias de resultados publicados, como hipóteses:

* Darmon–Merel **sobre ℤ** (a forma em ℕ de `BealDarmonMerel` perde as permutações
  `cⁿ − bⁿ = aᵏ`);
* `A³ + B³ = Cⁿ` sem solução primitiva não trivial para `3 ≤ n ≤ 10⁹`
  (ver arXiv:2412.11933 e referências).

Expoentes 3..200: o residual vai de 6.459.096 para 4.609.156 triplos.
Não são resultados novos. O2 continua aberta; `CLOSED_MATH = false`.
-/

namespace ATK.BealConfronto

open ATK.Conditional.Beal ATK.BealCompleto ATK.BealReduction

def DMQuadZ : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B → A ^ n + B ^ n ≠ C ^ 2

def DMCuboZ : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B → A ^ n + B ^ n ≠ C ^ 3

def Cubos33 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 10 ^ 9 → ∀ A B C : ℤ,
    A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B → A ^ 3 + B ^ 3 ≠ C ^ n

/-- Permutação: `n` ímpar divide `y` e `z`, `k` divide `x` ⇒ `(cᵗ)ⁿ + (−bˢ)ⁿ = (aʳ)ᵏ`. -/
theorem sem_perm {a b c x y z n k : ℕ}
    (h : ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B → A ^ n + B ^ n ≠ C ^ k)
    (hn : Odd n) (hk : k ∣ x) (hy : n ∣ y) (hz : n ∣ z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hy0 : 0 < y) (hz0 : 0 < z) (hab : Nat.Coprime a b) (heq : a ^ x + b ^ y = c ^ z) : False := by
  have hbc : Nat.Coprime b c := coprime_bc_de_ab hy0 hz0 heq hab
  obtain ⟨r, rfl⟩ := hk
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨t, rfl⟩ := hz
  have hco : IsCoprime ((c : ℤ) ^ t) (-((b : ℤ) ^ s)) :=
    ((Nat.isCoprime_iff_coprime.mpr hbc.symm).pow).neg_right
  refine h ((c : ℤ) ^ t) (-((b : ℤ) ^ s)) ((a : ℤ) ^ r)
    (pow_ne_zero _ (by exact_mod_cast hc.ne'))
    (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hb.ne')))
    (pow_ne_zero _ (by exact_mod_cast ha.ne')) hco ?_
  have e : (a : ℤ) ^ (k * r) + (b : ℤ) ^ (n * s) = (c : ℤ) ^ (n * t) := by exact_mod_cast heq
  rw [hn.neg_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t n, mul_comm s n, mul_comm r k]
  linear_combination -e

/-- Dois primeiros expoentes múltiplos de 3. -/
theorem sem_33 (h : Cubos33) {a b c x y z : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hz : 3 ≤ z) (hzb : z ≤ 10 ^ 9) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (heq : a ^ x + b ^ y = c ^ z) : False := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  have hco : IsCoprime ((a : ℤ) ^ r) ((b : ℤ) ^ s) := (Nat.isCoprime_iff_coprime.mpr hab).pow
  refine h z hz hzb ((a : ℤ) ^ r) ((b : ℤ) ^ s) (c : ℤ)
    (pow_ne_zero _ (by exact_mod_cast ha.ne'))
    (pow_ne_zero _ (by exact_mod_cast hb.ne'))
    (by exact_mod_cast hc.ne') hco ?_
  rw [← pow_mul, ← pow_mul, mul_comm r 3, mul_comm s 3]
  exact_mod_cast heq

def CobertoDM (x y z : ℕ) : Prop :=
  ∃ n : ℕ, Odd n ∧
    ((((3 ∣ x ∧ 3 ≤ n) ∨ (2 ∣ x ∧ 5 ≤ n)) ∧ n ∣ y ∧ n ∣ z) ∨
     (((3 ∣ y ∧ 3 ≤ n) ∨ (2 ∣ y ∧ 5 ≤ n)) ∧ n ∣ x ∧ n ∣ z))

def Coberto33 (x y z : ℕ) : Prop :=
  (3 ∣ x ∧ 3 ∣ y ∧ z ≤ 10 ^ 9) ∨ (3 ∣ y ∧ 3 ∣ z ∧ x ≤ 10 ^ 9) ∨ (3 ∣ x ∧ 3 ∣ z ∧ y ≤ 10 ^ 9)

def ExclusaoResidualConfronto : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    ResidualFinal x y z ∧ ¬ CobertoDM x y z ∧ ¬ Coberto33 x y z →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z

theorem confronto (h2 : DMQuadZ) (h3 : DMCuboZ) (h33 : Cubos33) :
    ExclusaoResidualFinal ↔ ExclusaoResidualConfronto := by
  constructor
  · intro h a b c x y z ha hb hc hR
    exact h a b c x y z ha hb hc hR.1
  · intro h a b c x y z ha hb hc hR hab heq
    have hx : 2 < x := hR.1
    have hy : 2 < y := hR.2.1
    have hz : 2 < z := hR.2.2.1
    have heq' : b ^ y + a ^ x = c ^ z := by rw [add_comm]; exact heq
    by_cases hD : CobertoDM x y z
    · obtain ⟨n, hn, ⟨hk, hny, hnz⟩ | ⟨hk, hnx, hnz⟩⟩ := hD
      · rcases hk with ⟨h3x, hn3⟩ | ⟨h2x, hn5⟩
        · exact sem_perm (h3 n hn3) hn h3x hny hnz ha hb hc (by omega) (by omega) hab heq
        · exact sem_perm (h2 n (by omega)) hn h2x hny hnz ha hb hc (by omega) (by omega) hab heq
      · rcases hk with ⟨h3y, hn3⟩ | ⟨h2y, hn5⟩
        · exact sem_perm (h3 n hn3) hn h3y hnx hnz hb ha hc (by omega) (by omega) hab.symm heq'
        · exact sem_perm (h2 n (by omega)) hn h2y hnx hnz hb ha hc (by omega) (by omega)
            hab.symm heq'
    by_cases h3c : Coberto33 x y z
    · rcases h3c with ⟨h1, h2', hb9⟩ | ⟨h1, h2', hb9⟩ | ⟨h1, h2', hb9⟩
      · exact sem_33 h33 h1 h2' (by omega) hb9 ha hb hc hab heq
      · exact sem_perm (n := 3) (k := x) (h33 x (by omega) hb9)
          (by decide) dvd_rfl h1 h2' ha hb hc (by omega) (by omega) hab heq
      · exact sem_perm (n := 3) (k := y) (h33 y (by omega) hb9)
          (by decide) dvd_rfl h1 h2' hb ha hc (by omega) (by omega) hab.symm heq'
    exact h a b c x y z ha hb hc ⟨hR, hD, h3c⟩ hab heq

end ATK.BealConfronto

#print axioms ATK.BealConfronto.confronto
