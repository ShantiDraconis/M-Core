import ATK.BealCanalDois20261231

-- Serve a: beal. Canal para p = 2 na orientação diferença (k ≥ 1): canal existe na base de aˣ.

/-! # Beal: canal p = 2, orientação diferença

`aˣ + B^(2^(k+1)) = C^(2^(k+1))` com `k ≥ 1`: `S = C^(2^k) + B^(2^k)` divide `aˣ`, não é potência de 2
(`S ≡ 1, 2 mod 4` e `S > 2`), e todo primo ímpar de `S` é `≡ 1 mod 2^(k+1)`. Logo `a` tem um primo
`l ≡ 1 mod 2^(k+1)`.
-/

namespace ATK.BealCanalDois

theorem sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  have : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases this with h1 | h1 <;> simp [Nat.pow_mod, h1]

theorem existe_primo_impar {S : ℕ} (h2 : 2 < S) (h4 : S % 4 ≠ 0) : ∃ l, l.Prime ∧ l ∣ S ∧ l ≠ 2 := by
  rcases Nat.even_or_odd S with ⟨m, hm⟩ | hodd
  · have hmodd : m % 2 = 1 := by omega
    have hm1 : m ≠ 1 := by omega
    refine ⟨m.minFac, Nat.minFac_prime hm1, (Nat.minFac_dvd m).trans ⟨2, by omega⟩, ?_⟩
    intro h; have := Nat.minFac_dvd m; rw [h] at this; omega
  · have hS1 : S ≠ 1 := by omega
    refine ⟨S.minFac, Nat.minFac_prime hS1, Nat.minFac_dvd S, ?_⟩
    intro h; have := Nat.minFac_dvd S; rw [h] at this
    obtain ⟨r, hr⟩ := hodd; omega

theorem canal_dois_diferenca {a b c x y z k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 1 ≤ k)
    (hab : a.Coprime b) (hy : 2 ^ (k + 1) ∣ y) (hz : 2 ^ (k + 1) ∣ z) (he : a ^ x + b ^ y = c ^ z) :
    ∃ l, l.Prime ∧ l ∣ a ∧ 2 ^ (k + 1) ∣ l - 1 := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨v, rfl⟩ := hz
  set B := b ^ u with hB
  set C := c ^ v with hC
  set P := B ^ 2 ^ k
  set Q := C ^ 2 ^ k
  have hBpos : 0 < B := pow_pos hb _
  have he' : a ^ x + P ^ 2 = Q ^ 2 := by
    simp only [P, Q, hB, hC, ← pow_mul]
    rw [show u * 2 ^ k * 2 = 2 ^ (k + 1) * u by ring, show v * 2 ^ k * 2 = 2 ^ (k + 1) * v by ring]; exact he
  have hax : 0 < a ^ x := pow_pos ha _
  have hPpos : 0 < P := pow_pos hBpos _
  have hPQ : P < Q := by nlinarith
  have hfac : a ^ x = (Q - P) * (Q + P) := by
    have : a ^ x = Q ^ 2 - P ^ 2 := by omega
    rw [this, Nat.sq_sub_sq, mul_comm]
  -- paridade
  have hcopBC : ¬ (2 ∣ B ∧ 2 ∣ C) := by
    rintro ⟨h2b, h2c⟩
    have h2b' : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow h2b
    have h2a : 2 ∣ a ^ x := by
      have : 2 ∣ Q ^ 2 - P ^ 2 := Nat.dvd_sub (dvd_pow (dvd_pow h2c (by positivity)) two_ne_zero)
        (dvd_pow (dvd_pow h2b (by positivity)) two_ne_zero)
      omega
    have := Nat.dvd_gcd (Nat.prime_two.dvd_of_dvd_pow h2a) h2b'
    rw [hab.gcd_eq_one] at this; omega
  set S := Q + P
  have hkk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hPsq : P = (B ^ 2 ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]; show B ^ 2 ^ k = B ^ (2 ^ (k - 1) * 2); congr 1; rw [hkk, mul_comm]
  have hQsq : Q = (C ^ 2 ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]; show C ^ 2 ^ k = C ^ (2 ^ (k - 1) * 2); congr 1; rw [hkk, mul_comm]
  have hS4 : S % 4 ≠ 0 := by
    rcases Nat.even_or_odd B with hBe | hBo <;> rcases Nat.even_or_odd C with hCe | hCo
    · exact absurd ⟨hBe.two_dvd, hCe.two_dvd⟩ hcopBC
    · have hP : P % 2 = 0 := by
        simp only [P]; exact Nat.even_iff.mp (hBe.pow_of_ne_zero (by positivity))
      have hQ : Q % 2 = 1 := by simp only [Q]; exact Nat.odd_iff.mp (hCo.pow)
      omega
    · have hP : P % 2 = 1 := by simp only [P]; exact Nat.odd_iff.mp (hBo.pow)
      have hQ : Q % 2 = 0 := by
        simp only [Q]; exact Nat.even_iff.mp (hCe.pow_of_ne_zero (by positivity))
      omega
    · have hP : P % 4 = 1 := by rw [hPsq]; exact sq_mod_four_of_odd (Nat.odd_iff.mp hBo.pow)
      have hQ : Q % 4 = 1 := by rw [hQsq]; exact sq_mod_four_of_odd (Nat.odd_iff.mp hCo.pow)
      omega
  have hS2 : 2 < S := by omega
  obtain ⟨l, hl, hlS, hl2⟩ := existe_primo_impar hS2 hS4
  have hla : l ∣ a := hl.dvd_of_dvd_pow (hfac ▸ dvd_mul_of_dvd_right hlS _)
  have hlB : ¬ l ∣ B := by
    intro h
    have := Nat.dvd_gcd hla (hl.dvd_of_dvd_pow h)
    rw [hab.gcd_eq_one] at this; exact hl.one_lt.ne' (Nat.dvd_one.mp this)
  exact ⟨l, hl, hla, dvd_sub_one_of_dvd_add_pow_two_pow hl hl2 hlB (by simpa [S, P, Q] using hlS)⟩

/-- A outra orientação diferença (2^(k+1) em x e z): canal em `b`. -/
theorem canal_dois_diferenca' {a b c x y z k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 1 ≤ k)
    (hab : a.Coprime b) (hx : 2 ^ (k + 1) ∣ x) (hz : 2 ^ (k + 1) ∣ z) (he : a ^ x + b ^ y = c ^ z) :
    ∃ l, l.Prime ∧ l ∣ b ∧ 2 ^ (k + 1) ∣ l - 1 :=
  canal_dois_diferenca hb ha hk hab.symm hx hz (by rw [add_comm]; exact he)

#print axioms canal_dois_diferenca
#print axioms canal_dois_diferenca'
end ATK.BealCanalDois
