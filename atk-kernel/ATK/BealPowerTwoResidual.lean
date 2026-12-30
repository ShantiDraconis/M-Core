import ATK.BealEvenFLTResidual

/-! A primitive power-of-two first summand cannot be accompanied by two
nontrivial even powers of positive naturals. -/
namespace ATK.BealPowerTwoResidual

open ATK.Conditional.Beal ATK.BealReduction ATK.BealEvenFLTResidual

theorem odd_power_add_one_not_two_pow {b r k : ℕ} (hb : 1 < b) (hbo : Odd b)
    (hr : 2 ≤ r) : b ^ r + 1 ≠ 2 ^ k := by
  intro heq
  have hbig : b + 1 < b ^ r + 1 := by
    have h := pow_lt_pow_right₀ hb (show 1 < r by omega)
    rw [pow_one] at h
    omega
  rcases Nat.even_or_odd r with he | ho
  · obtain ⟨m, hm⟩ := he
    have h4 : b^2 ≡ 1 [MOD 4] := by
      obtain ⟨t, ht⟩ := hbo
      rw [ht, Nat.ModEq]
      have e : (2*t+1)^2 = 4*(t*t+t)+1 := by ring
      rw [e]
      simp
    have hmod : b^r+1 ≡ 2 [MOD 4] := by
      rw [show r=2*m by omega, pow_mul]
      simpa using (h4.pow m).add_right 1
    have hk : 2 ≤ k := by
      by_contra h
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl|rfl <;> norm_num at heq <;> omega
    have hd : 4 ∣ 2^k := by
      exact (show 4 ∣ 2^2 by decide).trans (pow_dvd_pow 2 hk)
    rw [heq, Nat.ModEq, (Nat.dvd_iff_mod_eq_zero.mp hd)] at hmod
    norm_num at hmod
  · have hd : b+1 ∣ b^r+1 := by simpa using ho.nat_add_dvd_pow_add_pow b 1
    rw [heq] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hjk : j < k := by
      rw [hj, heq] at hbig
      exact (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).lt_iff_lt.mp hbig
    have h2d : 2*(b+1) ∣ 2^k := by
      rw [hj, ← pow_succ']
      exact pow_dvd_pow 2 (by omega)
    have hmod : b^2 ≡ 1 [MOD (2*(b+1))] := by
      obtain ⟨t, ht⟩ := hbo
      have e : b^2=2*(b+1)*t+1 := by rw [ht]; ring
      rw [e]
      exact Nat.ModEq.modulus_mul_add
    obtain ⟨m, hm⟩ := ho
    have hrmod : b^r+1 ≡ b+1 [MOD (2*(b+1))] := by
      rw [show r=2*m+1 by omega,pow_succ,pow_mul]
      simpa using ((hmod.pow m).mul_right b).add_right 1
    rw [heq, Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h2d,
      Nat.mod_eq_of_lt (show b+1<2*(b+1) by omega)] at hrmod
    omega

theorem square_difference_power_two {B C n : ℕ} (hB : Odd B) (hC : Odd C)
    (h : 2^n+B^2=C^2) : ∃ k, B+1=2^k ∧ C=B+2 := by
  have hBC : B<C := by
    by_contra hn
    have hle : C^2 ≤ B^2 := pow_le_pow_left₀ (Nat.zero_le C) (by omega) 2
    have hp : 0<2^n := by positivity
    omega
  have hfactor : (C-B)*(C+B)=2^n := by
    have h1 := Nat.sq_sub_sq C B
    rw [← h, Nat.add_sub_cancel_right] at h1
    simpa [mul_comm] using h1.symm
  have hD : C-B ∣ 2^n := ⟨C+B,hfactor.symm⟩
  have hS : C+B ∣ 2^n := ⟨C-B,by rw [← hfactor,mul_comm]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hD
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hS
  have hB0 : 0<B := hB.pos
  have hij : i < j := by
    have hlt : C-B < C+B := by omega
    rw [hi,hj] at hlt
    exact (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).lt_iff_lt.mp hlt
  have hi0 : i ≠ 0 := by
    intro hi0
    rw [hi0,pow_zero] at hi
    obtain ⟨b,hb⟩ := hB
    obtain ⟨c,hc⟩ := hC
    omega
  have hi1 : i=1 := by
    by_contra hnot
    have hi2 : 2 ≤ i := by omega
    have h1 : 4 ∣ C-B := by rw [hi]; exact (show 4 ∣ 2^2 by decide).trans (pow_dvd_pow 2 hi2)
    have h2 : 4 ∣ C+B := by rw [hj]; exact (show 4 ∣ 2^2 by decide).trans (pow_dvd_pow 2 (by omega))
    obtain ⟨m,hm⟩ := h1
    obtain ⟨l,hl⟩ := h2
    obtain ⟨c,hc⟩ := hC
    omega
  have hCB : C=B+2 := by rw [hi1,pow_one] at hi; omega
  have hj1 : j=(j-1)+1 := by omega
  have h2 : 2*(B+1)=2*2^(j-1) := by
    rw [← pow_succ', ← hj1, ← hj, hCB]
    omega
  exact ⟨j-1, by omega, hCB⟩

theorem no_two_power_plus_even_power {a b c x y z : ℕ}
    (ha : ∃ l, 0<l ∧ a=2^l) (hb : 0<b) (hc : 0<c)
    (hy : 2 ∣ y) (hz : 2 ∣ z) (hy3 : 2<y) (hz3 : 2<z)
    (hx0 : 0<x) (hab : Nat.Coprime a b) :
    a^x+b^y ≠ c^z := by
  intro heq
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hy
  obtain ⟨s,rfl⟩ := hz
  have h2a : 2 ∣ 2^l := dvd_pow_self _ hl.ne'
  have hbodd : Odd b := Nat.coprime_two_left.mp (hab.coprime_dvd_left h2a)
  have hac : Nat.Coprime (2^l) c := coprime_ac_de_ab (by omega) (by omega) heq hab
  have hcodd : Odd c := Nat.coprime_two_left.mp (hac.coprime_dvd_left h2a)
  have hp : 2^(l*x)+(b^r)^2=(c^s)^2 := by
    simpa [← pow_mul,mul_comm r 2,mul_comm s 2] using heq
  obtain ⟨k,hk,hCB⟩ := square_difference_power_two hbodd.pow hcodd.pow hp
  rcases eq_or_lt_of_le (show 1 ≤ b by omega) with h1 | h1
  · have hC3 : c^s=3 := by rw [← h1] at hCB; simpa using hCB
    rcases eq_or_lt_of_le (show 1 ≤ c by omega) with hc1|hc1
    · rw [← hc1,one_pow] at hC3; omega
    · have hs2 : 2 ≤ s := by omega
      have hCge : 4 ≤ c^s := calc
        4 = (2:ℕ)^2 := by decide
        _ ≤ c^2 := pow_le_pow_left₀ (by omega) (by omega) 2
        _ ≤ c^s := pow_le_pow_right₀ (by omega) hs2
      omega
  · exact odd_power_add_one_not_two_pow h1 hbodd (by omega) hk


/-- Base-dependent covered domain, symmetric in the two left-hand summands. -/
def CoveredPowerTwo (a b x y z : ℕ) : Prop :=
  ((∃ l, 0<l ∧ a=2^l) ∧ 2 ∣ y ∧ 2 ∣ z) ∨
  ((∃ l, 0<l ∧ b=2^l) ∧ 2 ∣ x ∧ 2 ∣ z)

theorem covered_power_two_no_primitive {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 2<x) (hy : 2<y)
    (hz : 2<z) (hab : Nat.Coprime a b) (hcov : CoveredPowerTwo a b x y z) :
    a^x+b^y ≠ c^z := by
  rcases hcov with ⟨hpa,hy2,hz2⟩ | ⟨hpb,hx2,hz2⟩
  · exact no_two_power_plus_even_power hpa hb hc hy2 hz2 hy hz (by omega) hab
  · intro heq
    exact no_two_power_plus_even_power (a:=b) (b:=a) (c:=c) (x:=y) (y:=x) (z:=z) hpb ha hc hx2 hz2 hx hz (by omega) hab.symm
      (by rw [add_comm]; exact heq)

def ExclusaoResidualPowerTwo : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 5 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 7 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 11 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 13 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ 17 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 19 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) →
    ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) → ¬ (6 ∣ x ∧ 6 ∣ y ∧ 2 ∣ z) →
    ¬ CoveredEvenKnown x y z →
    ¬ CoveredPowerTwo a b x y z →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z


theorem even_known_iff_power_two : ExclusaoResidualEvenKnown ↔ ExclusaoResidualPowerTwo := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv _ hab
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv hab
    by_cases hcov : CoveredPowerTwo a b x y z
    · exact covered_power_two_no_primitive ha hb hc hx hy hz hab hcov
    · exact h a b c x y z ha hb hc hx hy hz h3 h4 h5 h7 h11 h13 h17 h19 h442 h424 h244 h662 hv hcov hab

theorem beal_iff_residual_power_two : BealConjectureQ ↔ ExclusaoResidualPowerTwo :=
  beal_iff_residual_even_known.trans even_known_iff_power_two

/-- Actual original producer receives the new, strictly reduced base-sensitive residual. -/
theorem original_consumer (h : ExclusaoResidualPowerTwo) :
    ATK.BealFermatDescent.ExclusaoResidualDescida :=
  ATK.BealFermatDescent.beal_iff_residual_descida.mp (beal_iff_residual_power_two.mpr h)

/-- This base family lies in a signature outside all the previous unconditional
exponent families, including the six even-known families. -/
theorem new_primitive_example (l b c : ℕ) (hl : 0<l) (hb : 0<b) (hc : 0<c)
    (hab : Nat.Coprime (2^l) b) : (2^l)^3+b^4 ≠ c^6 :=
  no_two_power_plus_even_power ⟨l,hl,rfl⟩ hb hc (by decide) (by decide) (by decide)
    (by decide) (by decide) hab

theorem new_signature_outside (l : ℕ) (hl : 0<l) (b : ℕ) :
    (∀ d ∈ [3,4,5,7,11,13,17,19], ¬ d ∣ Nat.gcd 3 (Nat.gcd 4 6)) ∧
    ¬ (4 ∣ 3 ∧ 4 ∣ 4 ∧ 2 ∣ 6) ∧ ¬ (4 ∣ 3 ∧ 2 ∣ 4 ∧ 4 ∣ 6) ∧
    ¬ (2 ∣ 3 ∧ 4 ∣ 4 ∧ 4 ∣ 6) ∧ ¬ (6 ∣ 3 ∧ 6 ∣ 4 ∧ 2 ∣ 6) ∧
    ¬ CoveredEvenKnown 3 4 6 ∧ CoveredPowerTwo (2^l) b 3 4 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,Or.inl ⟨⟨l,hl,rfl⟩,by decide,by decide⟩⟩
  rintro ⟨d,hd,hdx,_,_⟩
  have hd5 : 5 ≤ d := by unfold KnownPrime at hd; omega
  have hh := Nat.le_of_dvd (by decide : 0<3) hdx
  omega

end ATK.BealPowerTwoResidual
#print axioms ATK.BealPowerTwoResidual.odd_power_add_one_not_two_pow
#print axioms ATK.BealPowerTwoResidual.square_difference_power_two
#print axioms ATK.BealPowerTwoResidual.no_two_power_plus_even_power

#print axioms ATK.BealPowerTwoResidual.covered_power_two_no_primitive
#print axioms ATK.BealPowerTwoResidual.beal_iff_residual_power_two
#print axioms ATK.BealPowerTwoResidual.original_consumer
#print axioms ATK.BealPowerTwoResidual.new_primitive_example
#print axioms ATK.BealPowerTwoResidual.new_signature_outside
