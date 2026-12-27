import ATK.DarmonMerelSeis
namespace ATK.DarmonMerelEvenFLT
open ATK.DarmonMerelReducao ATK.BealDarmonMerel
theorem even_exponent_odd {d A B C : ℕ} (hd : 2 < d) (hF : FermatLastTheoremFor d) (hA : Odd A) (hB : 0 < B) (hAB : Nat.Coprime A B)
    (h : A ^ (2*d) + B ^ (2*d) = C ^ 2) : False := by
  have h' : (A ^ d) ^ 2 + (B ^ d) ^ 2 = C ^ 2 := by
    simpa [← pow_mul, mul_comm d 2] using h
  have hBe : Even B := by
    by_contra hBo
    rw [Nat.not_even_iff_odd] at hBo
    have hA4 : (A ^ d) % 4 = 1 ∨ (A ^ d) % 4 = 3 := by
      obtain ⟨k, hk⟩ := (hA.pow : Odd (A ^ d))
      omega
    have hB4 : (B ^ d) % 4 = 1 ∨ (B ^ d) % 4 = 3 := by
      obtain ⟨k, hk⟩ := (hBo.pow : Odd (B ^ d))
      omega
    have hC4 : C % 4 = 0 ∨ C % 4 = 1 ∨ C % 4 = 2 ∨ C % 4 = 3 := by omega
    have hm : ((A ^ d) ^ 2 + (B ^ d) ^ 2) % 4 = C ^ 2 % 4 := by rw [h']
    rw [Nat.add_mod, Nat.pow_mod (A ^ d), Nat.pow_mod (B ^ d), Nat.pow_mod C] at hm
    rcases hA4 with h1 | h1 <;> rcases hB4 with h2 | h2 <;>
      rcases hC4 with h3 | h3 | h3 | h3 <;> rw [h1, h2, h3] at hm <;> norm_num at hm
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · have : 0 < A ^ (2*d) + B ^ (2*d) := by positivity
      rw [h] at this
      norm_num at this
    · exact hC
  have hpt : PythagoreanTriple ((A : ℤ) ^ d) ((B : ℤ) ^ d) (C : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [pow_two] using h' : A ^ d * A ^ d + B ^ d * B ^ d = C * C)
  have hgcd : Int.gcd ((A : ℤ) ^ d) ((B : ℤ) ^ d) = 1 := by
    have : ((A : ℤ) ^ d) = ((A ^ d : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((B : ℤ) ^ d) = ((B ^ d : ℕ) : ℤ) := by push_cast; rfl
    rw [this, h2, Int.gcd_natCast_natCast]
    exact Nat.Coprime.pow d d hAB
  have hpar : (A : ℤ) ^ d % 2 = 1 := by
    have : Odd ((A : ℤ) ^ d) := by exact_mod_cast hA.pow
    exact Int.odd_iff.mp this
  obtain ⟨m, n, hx, hy, -, hmn, hpar2, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hpt hgcd hpar (by exact_mod_cast hC)
  -- `m > n > 0`
  have hBpos : (0 : ℤ) < (B : ℤ) ^ d := by positivity
  have hApos : (0 : ℤ) < (A : ℤ) ^ d := by
    have : 0 < A := hA.pos
    positivity
  have hmpos : 0 < m := by
    rcases hm0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hy; simp at hy; linarith
  have hnpos : 0 < n := by
    by_contra hn
    push Not at hn
    have : 2 * m * n ≤ 0 := by nlinarith
    linarith
  have hnm : n < m := by
    by_contra hc
    push Not at hc
    have : m ^ 2 - n ^ 2 ≤ 0 := by nlinarith
    linarith
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hnpos.le
  have hNM : N < M := by exact_mod_cast hnm
  have hN0 : 0 < N := by exact_mod_cast hnpos
  -- de volta a `ℕ`
  have hx' : (M - N) * (M + N) = A ^ d := by
    have : (((M - N) * (M + N) : ℕ) : ℤ) = ((A ^ d : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hNM.le]
      linear_combination -hx
    exact_mod_cast this
  have hy' : 2 * M * N = B ^ d := by
    have : ((2 * M * N : ℕ) : ℤ) = ((B ^ d : ℕ) : ℤ) := by
      push_cast
      linear_combination -hy
    exact_mod_cast this
  have hcop : Nat.Coprime M N := by
    rw [Int.gcd_natCast_natCast] at hmn
    exact hmn
  have hparN : (M % 2 = 0 ∧ N % 2 = 1) ∨ (M % 2 = 1 ∧ N % 2 = 0) := by omega
  -- `M − N` e `M + N` são coprimos, logo potências de ordem d
  have hcop2 : Nat.Coprime (M - N) (M + N) := by
    have h1 : Nat.gcd (M - N) (M + N) ∣ 2 * M := by
      have := Nat.dvd_add (Nat.gcd_dvd_left (M - N) (M + N)) (Nat.gcd_dvd_right (M - N) (M + N))
      rwa [show M - N + (M + N) = 2 * M by omega] at this
    have h2 : Nat.gcd (M - N) (M + N) ∣ 2 * N := by
      have := Nat.dvd_sub (Nat.gcd_dvd_right (M - N) (M + N)) (Nat.gcd_dvd_left (M - N) (M + N))
      rwa [show M + N - (M - N) = 2 * N by omega] at this
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left, hcop, mul_one] at h3
    rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h4 | h4
    · exact h4
    · exfalso
      have h5 := Nat.gcd_dvd_right (M - N) (M + N)
      rw [h4] at h5
      omega
  obtain ⟨s, hs⟩  := exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hcop2) hx'
  obtain ⟨t, ht⟩  := exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hcop2.symm) (show (M + N) * (M - N) = A ^ d by rw [mul_comm]; exact hx')
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [zero_pow (by omega : d ≠ 0)] at hs
    omega
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [zero_pow (by omega : d ≠ 0)] at ht
    omega
  rcases hparN with ⟨hM2, hN2⟩ | ⟨hM2, hN2⟩
  · have h2N : Nat.Coprime 2 N := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN2)
    have hcMN : Nat.Coprime (2 * M) N := h2N.mul_left hcop
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hcMN) hy'
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp [zero_pow (by omega : d ≠ 0)] at hu
      omega
    exact hF s t u hs0 ht0 hu0 (by rw [← hs, ← ht, ← hu]; omega)
  · have h2M : Nat.Coprime 2 M := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM2)
    have hcNM : Nat.Coprime (2 * N) M := h2M.mul_left hcop.symm
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hcNM)
      (show (2*N)*M = B^d by rw [show (2*N)*M = 2*M*N by ring]; exact hy')
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp [zero_pow (by omega : d ≠ 0)] at hu
      omega
    exact hF s u t hs0 hu0 ht0 (by rw [← hs, ← ht, ← hu]; omega)

/-- Primitive even-exponent square exclusion from the corresponding Fermat theorem and the
classification of Pythagorean triples. -/
theorem dmSq_even_of_flt {d : ℕ} (hd : 2 < d) (hF : FermatLastTheoremFor d) : DMSq (2*d) := by
  intro A B C hA hB hAB h
  rcases Nat.even_or_odd A with hAe | hAo
  · rcases Nat.even_or_odd B with hBe | hBo
    · have h2 : 2 ∣ Nat.gcd A B := Nat.dvd_gcd (even_iff_two_dvd.mp hAe) (even_iff_two_dvd.mp hBe)
      rw [hAB] at h2
      omega
    · exact even_exponent_odd hd hF hBo hA hAB.symm (by rw [add_comm]; exact h)
  · exact even_exponent_odd hd hF hAo hB hAB h


end ATK.DarmonMerelEvenFLT
#print axioms ATK.DarmonMerelEvenFLT.dmSq_even_of_flt
