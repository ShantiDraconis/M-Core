import ATK.BealCanalDoisDif20261231

-- Serve a: beal. Canal p = 2 na soma: existência do primo (c é ímpar e maior que 1).

namespace ATK.BealCanalDois

/-- Soma com `2^(k+1)` nos dois expoentes e `z ≥ 2`: `c` tem um primo `l` com `2^(k+2) ∣ l − 1`. -/
theorem canal_dois_soma_existe {a b c x y z k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hx : 2 ^ (k + 1) ∣ x) (hy : 2 ^ (k + 1) ∣ y) (hx0 : 0 < x) (hy0 : 0 < y) (hz : 2 ≤ z) (he : a ^ x + b ^ y = c ^ z) :
    ∃ l, l.Prime ∧ l ∣ c ∧ 2 ^ (k + 2) ∣ l - 1 := by
  have h2x : 2 ∣ x := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hx
  have h2y : 2 ∣ y := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hy
  obtain ⟨x', rfl⟩ := h2x
  obtain ⟨y', rfl⟩ := h2y
  have hA : a ^ (2 * x') = (a ^ x') ^ 2 := by rw [← pow_mul, mul_comm]
  have hB : b ^ (2 * y') = (b ^ y') ^ 2 := by rw [← pow_mul, mul_comm]
  -- c ímpar
  have hcodd : c % 2 = 1 := by
    by_contra hc
    have hc2 : 2 ∣ c := by omega
    have h4 : 4 ∣ c ^ z := by
      have : 2 ^ 2 ∣ c ^ z := (pow_dvd_pow_of_dvd hc2 2).trans (pow_dvd_pow c hz)
      simpa using this
    rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
    · have := Nat.dvd_gcd hae.two_dvd hbe.two_dvd; rw [hab.gcd_eq_one] at this; omega
    · have h1 : 2 ∣ a ^ (2 * x') + b ^ (2 * y') := he ▸ (dvd_pow hc2 (by omega))
      have h2 : 2 ∣ a ^ (2 * x') := dvd_pow hae.two_dvd (by omega)
      have : 2 ∣ b ^ (2 * y') := (Nat.dvd_add_right h2).1 h1
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      exact absurd (Nat.odd_iff.mp hbo) (by omega)
    · have h1 : 2 ∣ a ^ (2 * x') + b ^ (2 * y') := he ▸ (dvd_pow hc2 (by omega))
      have h2 : 2 ∣ b ^ (2 * y') := dvd_pow hbe.two_dvd (by omega)
      have : 2 ∣ a ^ (2 * x') := (Nat.dvd_add_left h2).1 h1
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      exact absurd (Nat.odd_iff.mp hao) (by omega)
    · have h1 : (a ^ x') ^ 2 % 4 = 1 := sq_mod_four_of_odd (Nat.odd_iff.mp hao.pow)
      have h2 : (b ^ y') ^ 2 % 4 = 1 := sq_mod_four_of_odd (Nat.odd_iff.mp hbo.pow)
      rw [hA, hB] at he
      omega
  have hc1 : c ≠ 1 := by
    rintro rfl
    have : 0 < a ^ (2 * x') := pow_pos ha _
    have : 0 < b ^ (2 * y') := pow_pos hb _
    simp at he; omega
  refine ⟨c.minFac, Nat.minFac_prime hc1, Nat.minFac_dvd c, ?_⟩
  refine canal_dois_soma hab hx hy (by
    rw [show 2 * x' = 2 * x' from rfl]; exact he) (by omega) _ (Nat.minFac_prime hc1) (Nat.minFac_dvd c) ?_
  intro h; have := Nat.minFac_dvd c; rw [h] at this; omega

#print axioms canal_dois_soma_existe
end ATK.BealCanalDois
