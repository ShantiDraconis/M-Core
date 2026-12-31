import ATK.LURNI
import ATK.BealQ4PrimeFive
namespace ATK.BealFermatDescent

theorem q4_cubic_even_cubic_lifts_odd_fourth {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (haodd : a%2=1) (hve : 2∣v) (hwe : 2∣w) (hab : a.Coprime b)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) : ¬3∣a ∧ 6∣b := by
  have h3a : ¬3∣a := by
    intro h3
    rcases q4_cubic_three_dvd_odd_exponents ha hb hu hv hw haodd h3 hab he with h|h
    · rw [h] at hve
      exact (by decide : ¬ 2∣(1:ℕ)) hve
    · rw [h] at hwe
      exact (by decide : ¬ 2∣(1:ℕ)) hwe
  refine ⟨h3a,?_⟩
  obtain ⟨j,hj⟩ := hve
  obtain ⟨k,hk⟩ := hwe
  have hnew : (a^u)^4+(b^j)^6=(c^k)^6 := by
    have hh1 : 4*u=u*4 := by ring
    have hh2 : 3*v=j*6 := by rw [hj]; ring
    have hh3 : 3*w=k*6 := by rw [hk]; ring
    rw [←pow_mul,←pow_mul,←pow_mul,←hh1,←hh2,←hh3]
    exact he
  have h3a' : ¬3∣a^u := fun h => h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have hmod9 : ((a^u : ℕ) : ZMod 9)^4 + ((b^j : ℕ) : ZMod 9)^6 = ((c^k : ℕ) : ZMod 9)^6 := by
    simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 9)) hnew
  have h3unit : (a^u)%3 ≠ 0 := fun h => h3a' (Nat.dvd_iff_mod_eq_zero.mpr h)
  have h3unit' : (((a^u : ℕ) : ZMod 9).val)%3 ≠ 0 := by
    change ((a^u)%9)%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
    exact h3unit
  have htable : ∀ A B C : ZMod 9, A.val%3≠0 → A^4+B^6=C^6 → B.val%3=0 := by decide
  have hB := htable _ _ _ h3unit' hmod9
  change ((b^j)%9)%3=0 at hB
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣9)] at hB
  have h3b : 3∣b := (by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hB)
  have ho := (q4_odd_cubic_signature_of_solution ha hb hu hv hw haodd hab he).1 h3a
  have h2b : 2∣b := by
    rcases ho with h|h
    · apply (by decide : Nat.Prime 2).dvd_of_dvd_pow (n:=v)
      rw [Nat.dvd_iff_mod_eq_zero,←Nat.mod_mod_of_dvd (b^v) (by decide : 2∣16),h.1]
    · have h16 : ((b^j : ℕ) : ZMod 16)^2=15 := by
        have hh : b^v=(b^j)^2 := by rw [hj,←pow_mul,mul_comm]
        have hcast : ((b^v : ℕ) : ZMod 16) = 15 := by
          apply ZMod.val_injective
          change b^v%16 = 15
          exact h.1
        rw [hh,Nat.cast_pow] at hcast
        exact hcast
      exact False.elim ((by decide : ∀ t : ZMod 16, t^2≠15) _ h16)
  have hcop : Nat.Coprime 2 3 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h2b h3b

#print axioms q4_cubic_even_cubic_lifts_odd_fourth

def Q4EvenLiftRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w → 2∣v → 2∣w →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ a%2=1) → ¬3∣a ∧ 6∣b) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ b%2=1) → ¬3∣b ∧ 6∣a)

theorem q4_even_lift_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q4EvenLiftRestriction a b c x y z := by
  intro u v w hu hv hw hve hwe
  constructor
  · rintro ⟨hx,hy,hz,ho⟩
    exact q4_cubic_even_cubic_lifts_odd_fourth ha hb hu hv hw ho hve hwe hab
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz,ho⟩
    exact q4_cubic_even_cubic_lifts_odd_fourth hb ha hu hv hw ho hve hwe hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4ExactEvenLift : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_prime_five_iff_even_lift :
    ExclusaoResidualDescidaQ4ExactPrimeFive ↔ ExclusaoResidualDescidaQ4ExactEvenLift := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf
      (q4_even_lift_restriction_of_solution ha hb hab hEq) hEq

#print axioms Q4EvenLiftRestriction
#print axioms q4_even_lift_restriction_of_solution
#print axioms ExclusaoResidualDescidaQ4ExactEvenLift
#print axioms residual_prime_five_iff_even_lift
end ATK.BealFermatDescent

namespace ATK.BealFermatDescent
/-- A genuine equality of positive powers is exactly upper-pole balance;
the denominator is automatically nonzero and the original natural
Diophantine equation is recovered before applying modular restrictions. -/
theorem positive_power_balance_iff {a b c p q r : ℕ} (ha : 0<a) :
    ATK.LURNI.realBalance ((a^p+b^q : ℕ) : ℝ) ((c^r : ℕ) : ℝ) = 1 ↔
      a^p+b^q=c^r := by
  have hpos : 0 < a^p+b^q := lt_of_lt_of_le (pow_pos ha _) (Nat.le_add_right _ _)
  have hn : (((a^p+b^q : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [ATK.LURNI.real_balance_eq_one_iff (Or.inl hn)]
  exact Nat.cast_inj

theorem q4_even_lift_of_positive_balance {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (haodd : a%2=1) (hve : 2∣v) (hwe : 2∣w) (hab : a.Coprime b)
    (he : ATK.LURNI.realBalance ((a^(4*u)+b^(3*v) : ℕ) : ℝ) ((c^(3*w) : ℕ) : ℝ) = 1) :
    ¬3∣a ∧ 6∣b :=
  q4_cubic_even_cubic_lifts_odd_fourth ha hb hu hv hw haodd hve hwe hab
    ((positive_power_balance_iff ha).mp he)

#print axioms positive_power_balance_iff
#print axioms q4_even_lift_of_positive_balance
end ATK.BealFermatDescent
