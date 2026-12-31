import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace ATK.BealResidualPrimeRepair

/-- The common residual-prime route is exactly restricted to odd
prime divisors of the three-exponent gcd; it is not a universal selector. -/
def compatible (p x y z : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z

theorem compatible_iff_gcd (p x y z : ℕ) :
    compatible p x y z ↔ p.Prime ∧ 2 < p ∧ p ∣ Nat.gcd x (Nat.gcd y z) := by
  simp only [compatible, Nat.dvd_gcd_iff, and_assoc]

/-- The raw doubled exponents give exactly the same condition for an odd
prime, rather than introducing a spurious common factor two. -/
theorem compatible_iff_doubled (p x y z : ℕ) :
    compatible p x y z ↔ p.Prime ∧ 2 < p ∧
       p ∣ 2*x ∧ p ∣ 2*y ∧ p ∣ 2*z := by
  constructor
  · rintro ⟨hp,hp2,hx,hy,hz⟩
    exact ⟨hp,hp2,dvd_mul_of_dvd_right hx 2,
      dvd_mul_of_dvd_right hy 2,dvd_mul_of_dvd_right hz 2⟩
  · rintro ⟨hp,hp2,hx,hy,hz⟩
    have hn : ¬ p ∣ 2 := fun h => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
    exact ⟨hp,hp2,(hp.dvd_mul.mp hx).resolve_left hn,
      (hp.dvd_mul.mp hy).resolve_left hn,(hp.dvd_mul.mp hz).resolve_left hn⟩

/-- Every exponent exceeding two has an admissible divisor, either four
or an odd prime. The three divisors need not be the same. -/
def allowed (e : ℕ) : Prop := e = 4 ∨ (e.Prime ∧ 2 < e)

theorem allowed_gt_two {e : ℕ} (h : allowed e) : 2 < e := by
  rcases h with rfl | ⟨_,h⟩
  · decide
  · exact h

theorem exists_allowed_dvd {n : ℕ} (hn : 2 < n) :
    ∃ e, allowed e ∧ e ∣ n := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨k,rfl⟩ := hpd
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    by_cases hq2 : q = 2
    · subst q
      obtain ⟨l,rfl⟩ := hqk
      exact ⟨4, Or.inl rfl, ⟨l,by omega⟩⟩
    · exact ⟨q,Or.inr ⟨hq,by have := hq.two_le; omega⟩,
        dvd_mul_of_dvd_right hqk 2⟩
  · exact ⟨p,Or.inr ⟨hp,by have := hp.two_le; omega⟩,hpd⟩

/-- An exponent can be absorbed into the base, preserving exponentiation
exactly and keeping the new base positive. -/
theorem compress_power {a n : ℕ} (ha : 0 < a) (hn : 2 < n) :
    ∃ e k b : ℕ, allowed e ∧ 0 < k ∧ n = e*k ∧ b = a^k ∧
      0 < b ∧ b^e = a^n := by
  obtain ⟨e,he,⟨k,hk⟩⟩ := exists_allowed_dvd hn
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    simp [hz] at hk
    omega
  refine ⟨e,k,a^k,he,hkpos,hk,rfl,pow_pos ha _,?_⟩
  rw [hk, ← pow_mul, Nat.mul_comm k e]

/-- The alternate lane treats (4 or odd prime)^3 exponent signatures,
preserving all three pairwise coprimality hypotheses and the equation.
No assertion of nonexistence of solutions is made here. -/
theorem compress_solution {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (heq : a^x + b^y = c^z) :
    ∃ A B C p q r : ℕ,
      allowed p ∧ allowed q ∧ allowed r ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧
      A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      A^p + B^q = C^r := by
  obtain ⟨p,i,A,hp,_,_,hA,hApos,hAx⟩ := compress_power ha hx
  obtain ⟨q,j,B,hq,_,_,hB,hBpos,hBy⟩ := compress_power hb hy
  obtain ⟨r,k,C,hr,_,_,hC,hCpos,hCz⟩ := compress_power hc hz
  refine ⟨A,B,C,p,q,r,hp,hq,hr,hApos,hBpos,hCpos,?_,?_,?_,?_⟩
  · rw [hA,hB]; exact (hab.pow_left _).pow_right _
  · rw [hA,hC]; exact (hac.pow_left _).pow_right _
  · rw [hB,hC]; exact (hbc.pow_left _).pow_right _
  · rw [hAx,hBy,hCz]; exact heq

def noCoprimeSolutions : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    2 < x → 2 < y → 2 < z →
    a.Coprime b → a.Coprime c → b.Coprime c →
    a^x + b^y ≠ c^z

def noReducedSolutions : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    allowed x → allowed y → allowed z →
    a.Coprime b → a.Coprime c → b.Coprime c →
    a^x + b^y ≠ c^z

/-- Exact replacement for the impossible common-prime normalization:
the reduced independent exponent problem is equivalent to the full
pairwise-coprime formulation. -/
theorem noCoprimeSolutions_iff_reduced :
    noCoprimeSolutions ↔ noReducedSolutions := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz hab hac hbc
    exact h a b c x y z ha hb hc (allowed_gt_two hx)
      (allowed_gt_two hy) (allowed_gt_two hz) hab hac hbc
  · intro h a b c x y z ha hb hc hx hy hz hab hac hbc hEq
    obtain ⟨A,B,C,p,q,r,hp,hq,hr,hA,hB,hC,hAB,hAC,hBC,hEq'⟩ :=
      compress_solution ha hb hc hx hy hz hab hac hbc hEq
    exact h A B C p q r hA hB hC hp hq hr hAB hAC hBC hEq'

#print axioms compatible_iff_gcd
#print axioms compatible_iff_doubled
#print axioms allowed_gt_two
#print axioms exists_allowed_dvd
#print axioms compress_power
#print axioms compress_solution
#print axioms noCoprimeSolutions_iff_reduced
end ATK.BealResidualPrimeRepair
