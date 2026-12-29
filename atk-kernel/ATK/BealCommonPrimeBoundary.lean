import ATK.BealSpecificationRepair
namespace ATK.BealCommonPrimeBoundary
open ATK.BealResidualPrimeRepair

theorem no_odd_prime_dvd_two_pow (k : ℕ) :
    ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ 2^k := by
  rintro ⟨p,hp,hp2,hpd⟩
  have h := hp.dvd_of_dvd_pow hpd
  exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)

theorem pow_two_of_no_odd_prime (n : ℕ) (hn : 0 < n)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n) :
    ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0,by simpa using h1⟩
    · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
      have hp2 : p = 2 := by
        by_contra hh
        have hpgt : 2 < p := by have := hp.two_le; omega
        exact h ⟨p,hp,hpgt,hpd⟩
      subst p
      obtain ⟨m,hm⟩ := hpd
      have hmpos : 0 < m := by omega
      have hmlt : m < n := by omega
      have hnm : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ m := by
        rintro ⟨p,hp,hp2,hd⟩
        exact h ⟨p,hp,hp2,hm ▸ dvd_mul_of_dvd_right hd 2⟩
      obtain ⟨k,hk⟩ := ih m hmlt hmpos hnm
      exact ⟨k+1,by rw [hm,hk,pow_succ']⟩

theorem common_prime_absent_iff_pow_two {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) :
    (¬ ∃ p, compatible p x y z) ↔ ∃ k, Nat.gcd x (Nat.gcd y z) = 2^k := by
  simp only [compatible_iff_gcd]
  constructor
  · exact pow_two_of_no_odd_prime _ (Nat.gcd_pos_of_pos_left _ hx)
  · rintro ⟨k,hk⟩
    rw [hk]
    exact no_odd_prime_dvd_two_pow k

/-- Common gcd greater than two is precisely the domain admitting a
single exponent of the reduced family. The mixed residual gcd=1 or 2
cannot be forced through any uniform common-exponent normalization. -/
theorem common_reduced_exponent_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∃ e, allowed e ∧ e ∣ x ∧ e ∣ y ∧ e ∣ z) ↔
       2 < Nat.gcd x (Nat.gcd y z) := by
  constructor
  · rintro ⟨e,he,hx',hy',hz'⟩
    have hd := Nat.dvd_gcd hx' (Nat.dvd_gcd hy' hz')
    exact lt_of_lt_of_le (allowed_gt_two he)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) hd)
  · intro h
    obtain ⟨e,he,hd⟩ := exists_allowed_dvd h
    exact ⟨e,he,hd.trans (Nat.gcd_dvd_left _ _),
      hd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)),
      hd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))⟩

/-- If a common reduced exponent exists, an exact solution transports to
the same exponent with positive bases and pairwise coprime preserved. -/
theorem common_reduced_solution {a b c x y z : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (heq : a^x + b^y = c^z)
    (hg : 2 < Nat.gcd x (Nat.gcd y z)) :
    ∃ A B C e : Nat, allowed e ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
      A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧ A^e + B^e = C^e := by
  obtain ⟨e,he,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ :=
    (common_reduced_exponent_iff hx hy hz).mpr hg
  refine ⟨a^i,b^j,c^k,e,he,pow_pos ha _,pow_pos hb _,pow_pos hc _,
    (hab.pow_left _).pow_right _,(hac.pow_left _).pow_right _,
    (hbc.pow_left _).pow_right _,?_⟩
  rw [← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm i e,
    Nat.mul_comm j e,Nat.mul_comm k e,← hi,← hj,← hk]
  exact heq

#print axioms no_odd_prime_dvd_two_pow
#print axioms pow_two_of_no_odd_prime
#print axioms common_prime_absent_iff_pow_two
#print axioms common_reduced_exponent_iff
#print axioms common_reduced_solution
end ATK.BealCommonPrimeBoundary
