-- NÃO COMPILADO. CONDICIONAL à hipótese EulerDoisCubos (não provada aqui).
import ATK.DarmonMerelSeis
open ATK.DarmonMerelSeis
def EulerDoisCubos : Prop := ∀ x y z : ℤ, IsCoprime x y → x ^ 3 + y ^ 3 = 2 * z ^ 3 → z = 0 ∨ x = y

theorem dif_seis (hE : EulerDoisCubos) {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : Nat.Coprime A B) (h : A ^ 2 + B ^ 6 = C ^ 6) : False := by
  have hz : (A:ℤ) ^ 2 + (B:ℤ) ^ 6 = (C:ℤ) ^ 6 := by exact_mod_cast h
  have key : ∀ p q : ℕ, 0 < p → 0 < q → Nat.Coprime p q → p % 2 = 1 → p ^ 2 + q ^ 2 = (C ^ 3) ^ 2 →
      ∃ M N : ℕ, 0 < N ∧ N < M ∧ Nat.Coprime M N ∧ (M + N) % 2 = 1 ∧
        (M - N) * (M + N) = p ∧ 2 * M * N = q ∧ M ^ 2 + N ^ 2 = C ^ 3 := by
    intro p q hp hq hpq hodd he
    have hpt : PythagoreanTriple (p:ℤ) (q:ℤ) ((C:ℤ) ^ 3) := by
      have : (p:ℤ) ^ 2 + (q:ℤ) ^ 2 = ((C:ℤ) ^ 3) ^ 2 := by exact_mod_cast he
      unfold PythagoreanTriple; linear_combination this
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ := PythagoreanTriple.coprime_classification' hpt
      (by rw [Int.gcd_natCast_natCast]; exact hpq) (by omega) (by positivity)
    have hpZ : (0:ℤ) < p := by exact_mod_cast hp
    have hqZ : (0:ℤ) < q := by exact_mod_cast hq
    have hm : 0 < m := by
      rcases h6.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at h2; simp at h2; omega
    have hn : 0 < n := by
      by_contra hc; push Not at hc
      have : 2 * m * n ≤ 0 := by nlinarith
      omega
    have hnm : n < m := by
      by_contra hc; push Not at hc
      have : m ^ 2 - n ^ 2 ≤ 0 := by nlinarith
      omega
    obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    have hNM : N < M := by exact_mod_cast hnm
    refine ⟨M, N, by exact_mod_cast hn, hNM, by rwa [Int.gcd_natCast_natCast] at h4, by omega, ?_, ?_, ?_⟩
    · have : (((M - N) * (M + N) : ℕ) : ℤ) = (p:ℤ) := by
        push_cast [Nat.cast_sub hNM.le]; linear_combination -h1
      exact_mod_cast this
    · exact_mod_cast h2.symm
    · exact_mod_cast h3.symm
  rcases Nat.even_or_odd B with ⟨B₁, hB₁⟩ | hBo
  · have hAo : A % 2 = 1 := by
      by_contra hc
      have := Nat.dvd_gcd (show 2 ∣ A by omega) (show 2 ∣ B by omega)
      rw [hAB] at this; omega
    obtain ⟨M, N, hN, hNM, hcop, hpar, -, hq, hs⟩ := key A (B ^ 3) hA (pow_pos hB 3)
      (hAB.pow_right 3) hAo (by rw [← pow_mul, ← pow_mul]; exact h)
    have hMN : M * N = 4 * B₁ ^ 3 := by
      have : 2 * (M * N) = 2 * (4 * B₁ ^ 3) := by rw [← mul_assoc, hq, hB₁]; ring
      omega
    have fim : ∀ o e : ℕ, 0 < e → o % 2 = 1 → Nat.Coprime o e → o * e = 4 * B₁ ^ 3 →
        o ^ 2 + e ^ 2 = C ^ 3 → False := by
      intro o e he ho hc hp hsum
      obtain ⟨u, hu⟩ := par_cubo (Nat.odd_iff.mpr ho) hc hp
      have h1 : o * u ^ 3 = B₁ ^ 3 := by
        have : 4 * (o * u ^ 3) = 4 * B₁ ^ 3 := by rw [← hp, hu]; ring
        omega
      obtain ⟨v, hv⟩ := cubo (Nat.Coprime.coprime_dvd_right (show u ^ 3 ∣ e from ⟨4, by rw [hu]; ring⟩) hc) h1
      have hCv : Nat.Coprime C v := by
        by_contra hn
        obtain ⟨p, pp, pC, pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
        have po : p ∣ o := hv ▸ dvd_pow pv three_ne_zero
        have pe : p ∣ e ^ 2 := (Nat.dvd_add_right (dvd_pow po two_ne_zero)).mp (hsum ▸ dvd_pow pC three_ne_zero)
        exact pp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd po (pp.dvd_of_dvd_pow pe))
      have hcZ : IsCoprime (C:ℤ) ((v ^ 2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hCv.pow_right 2)
      push_cast at hcZ
      have e1 : ((v:ℤ) ^ 3) ^ 2 + (4 * (u:ℤ) ^ 3) ^ 2 = (C:ℤ) ^ 3 := by
        exact_mod_cast (show (v ^ 3) ^ 2 + (4 * u ^ 3) ^ 2 = C ^ 3 by rw [← hv, ← hu]; exact hsum)
      rcases hE C (-(v:ℤ) ^ 2) (2 * (u:ℤ) ^ 2) hcZ.neg_right (by linear_combination -e1) with h0 | h0
      · have : u = 0 := by simpa using h0
        subst this; simp at hu; omega
      · have : (0:ℤ) < C := by exact_mod_cast hC
        nlinarith [sq_nonneg (v:ℤ)]
    rcases Nat.even_or_odd M with hM | hM
    · rw [Nat.even_iff] at hM
      exact fim N M (by omega) (by omega) hcop.symm (by rw [mul_comm]; exact hMN) (by rw [add_comm]; exact hs)
    · rw [Nat.odd_iff] at hM
      exact fim M N hN hM hcop hMN hs
  · obtain ⟨M, N, hN, hNM, hcop, hpar, hp, -, hs⟩ := key (B ^ 3) A (pow_pos hB 3) hA (hAB.symm.pow_left 3)
      (Nat.odd_iff.mp hBo.pow) (by rw [← pow_mul, ← pow_mul, add_comm]; exact h)
    have hc2 : Nat.Coprime (M - N) (M + N) := by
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
      · have h5 := Nat.gcd_dvd_right (M - N) (M + N)
        rw [h4] at h5; omega
    obtain ⟨s, es⟩ := cubo hc2 hp
    obtain ⟨t, et⟩ := cubo hc2.symm (by rw [mul_comm]; exact hp)
    have hst : Nat.Coprime s t := Nat.Coprime.coprime_dvd_left (dvd_pow_self s three_ne_zero)
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self t three_ne_zero) (by rw [← es, ← et]; exact hc2))
    have c1 : (M:ℤ) - N = (s:ℤ) ^ 3 := by rw [← Nat.cast_sub hNM.le]; exact_mod_cast es
    have c2 : (M:ℤ) + N = (t:ℤ) ^ 3 := by exact_mod_cast et
    have c3 : (M:ℤ) ^ 2 + (N:ℤ) ^ 2 = (C:ℤ) ^ 3 := by exact_mod_cast hs
    have hcZ : IsCoprime ((s ^ 2 : ℕ) : ℤ) ((t ^ 2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hst.pow 2 2)
    push_cast at hcZ
    have heq : ((s:ℤ) ^ 2) ^ 3 + ((t:ℤ) ^ 2) ^ 3 = 2 * (C:ℤ) ^ 3 := by
      rw [show ((s:ℤ) ^ 2) ^ 3 = ((M:ℤ) - N) ^ 2 by rw [c1]; ring,
        show ((t:ℤ) ^ 2) ^ 3 = ((M:ℤ) + N) ^ 2 by rw [c2]; ring, ← c3]; ring
    rcases hE _ _ _ hcZ heq with h0 | h0
    · omega
    · have : s = t := Nat.pow_left_injective two_ne_zero (show s ^ 2 = t ^ 2 by exact_mod_cast h0)
      subst this; omega

theorem sem_solucao_266 (hE : EulerDoisCubos) {a b c x y z : ℕ} (hx : 2 ∣ x) (hy : 6 ∣ y) (hz : 6 ∣ z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : Nat.Coprime a b) : a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨t, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; obtain ⟨s, rfl⟩ := hz
  intro e
  exact dif_seis hE (pow_pos ha t) (pow_pos hb r) (pow_pos hc s) (hab.pow t r)
    (by rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm t 2, mul_comm r 6, mul_comm s 6]; exact e)
