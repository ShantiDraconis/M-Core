import ATK.BealCanalBase23p20261231

-- Serve a: beal. Canal do primo repetido para p = 2 (o caso que faltava ao `AllPrimePowerRestriction`, só p ímpar).

/-! # Beal: canal para p = 2 na orientação soma

Se `2^(k+1)` divide os dois expoentes da soma, `A^(2^(k+1)) + B^(2^(k+1)) = c^z` com `A, B` coprimos, então todo
primo ímpar `l ∣ c` satisfaz `2^(k+2) ∣ l − 1` (ordem de `A/B` em `ZMod l` é exatamente `2^(k+2)`).

* `dvd_sub_one_of_dvd_add_pow_two_pow`: o lema de ordem.
* `canal_dois_soma`: a restrição em toda solução coprima com `2^(k+1) ∣ x` e `2^(k+1) ∣ y`.
* `canal_dois_soma_23`: subclasse — nenhum primo ímpar de `c` pode ser `3` (pois `4 ∤ 2`).
-/

namespace ATK.BealCanalDois

theorem dvd_sub_one_of_dvd_add_pow_two_pow {l A B j : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hB : ¬ l ∣ B) (h : l ∣ A ^ 2 ^ j + B ^ 2 ^ j) : 2 ^ (j + 1) ∣ l - 1 := by
  haveI := Fact.mk hl
  have hB' : (B : ZMod l) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  set t : ZMod l := (A : ZMod l) * (B : ZMod l)⁻¹ with ht
  have hsum : (A : ZMod l) ^ 2 ^ j + (B : ZMod l) ^ 2 ^ j = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ l).2 h
    push_cast at this; exact this
  have hneg : t ^ 2 ^ j = -1 := by
    rw [ht, mul_pow, inv_pow]
    have hBp : (B : ZMod l) ^ 2 ^ j ≠ 0 := pow_ne_zero _ hB'
    field_simp
    linear_combination hsum
  have hne1 : (-1 : ZMod l) ≠ 1 := by
    intro h1
    have : ((2 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination -h1
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this)
  have hnot : ¬ t ^ 2 ^ j = 1 := by rw [hneg]; exact hne1
  have hfin : t ^ 2 ^ (j + 1) = 1 := by rw [pow_succ, pow_mul, hneg]; norm_num
  have hord : orderOf t = 2 ^ (j + 1) := orderOf_eq_prime_pow hnot hfin
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one ht0

theorem canal_dois_soma {a b c x y z k : ℕ} (hab : a.Coprime b) (hx : 2 ^ (k + 1) ∣ x)
    (hy : 2 ^ (k + 1) ∣ y) (he : a ^ x + b ^ y = c ^ z) (hz : 0 < z) :
    ∀ l : ℕ, l.Prime → l ∣ c → l ≠ 2 → 2 ^ (k + 2) ∣ l - 1 := by
  intro l hl hlc hl2
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hlsum : l ∣ (a ^ u) ^ 2 ^ (k + 1) + (b ^ v) ^ 2 ^ (k + 1) := by
    rw [← pow_mul, ← pow_mul, mul_comm u, mul_comm v, he]
    exact dvd_pow hlc hz.ne'
  have hlb : ¬ l ∣ b ^ v := by
    intro hb
    have hb' : l ∣ b := hl.dvd_of_dvd_pow hb
    have hbb : l ∣ (b ^ v) ^ 2 ^ (k + 1) := dvd_pow hb (pow_ne_zero _ two_ne_zero)
    have ha' : l ∣ (a ^ u) ^ 2 ^ (k + 1) := (Nat.dvd_add_left hbb).1 hlsum
    have ha : l ∣ a := hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow ha')
    have h1 : l ∣ 1 := by rw [← hab.gcd_eq_one]; exact Nat.dvd_gcd ha hb'
    exact hl.one_lt.ne' (Nat.dvd_one.mp h1)
  exact dvd_sub_one_of_dvd_add_pow_two_pow hl hl2 hlb hlsum
/-- Subclasse: `3` nunca divide `c` quando `4 ∣ x` e `4 ∣ y` (`8 ∤ 2`); em geral `c` só tem primos ímpares ≡ 1 mod `2^(k+2)`. -/
theorem tres_nao_divide {a b c x y z : ℕ} (hab : a.Coprime b) (hx : 2 ∣ x) (hy : 2 ∣ y)
    (he : a ^ x + b ^ y = c ^ z) (hz : 0 < z) : ¬ 3 ∣ c := by
  intro h3
  have := canal_dois_soma (k := 0) hab (by simpa using hx) (by simpa using hy) he hz 3 Nat.prime_three h3 (by norm_num)
  norm_num at this

#print axioms dvd_sub_one_of_dvd_add_pow_two_pow
#print axioms canal_dois_soma
#print axioms tres_nao_divide
end ATK.BealCanalDois
