import ATK.BealQ4OddCubic
namespace ATK.BealFermatDescent

theorem q4_cubic_three_free_mod5 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (h3 : ¬3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) :
    ¬5∣a ∧ (5∣b ∨ 5∣c) := by
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_free_exact ha hb h3 hab he
  have hc' : (c : ZMod 5)=(b : ZMod 5)+(r : ZMod 5)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hc
  have hq' : (c : ZMod 5)^2+(c : ZMod 5)*(b : ZMod 5)+(b : ZMod 5)^2=(s : ZMod 5)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hq
  have hA' : (a : ZMod 5)=(r : ZMod 5)*(s : ZMod 5) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hA
  have hprim : ¬ ((r : ZMod 5)*(s : ZMod 5)=0 ∧ (b : ZMod 5)=0) := by
    rintro ⟨hrs,hb0⟩
    have ha0 : (a : ZMod 5)=0 := hA'.trans hrs
    have hh := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a 5).mp ha0)
      ((ZMod.natCast_eq_zero_iff b 5).mp hb0)
    rw [hab.gcd_eq_one] at hh
    exact (by decide : ¬5∣(1:ℕ)) hh
  have hf : ∀ R S B C : ZMod 5, C=B+R^4 →
       C^2+C*B+B^2=S^4 → ¬(R*S=0∧B=0) →
       R*S≠0 ∧ (B=0 ∨ C=0) := by decide
  obtain ⟨hn,hbc⟩ := hf _ _ _ _ hc' hq' hprim
  refine ⟨?_,?_⟩
  · intro h
    exact hn (hA'.symm.trans ((ZMod.natCast_eq_zero_iff a 5).mpr h))
  · rcases hbc with h|h
    · exact Or.inl ((ZMod.natCast_eq_zero_iff b 5).mp h)
    · exact Or.inr ((ZMod.natCast_eq_zero_iff c 5).mp h)

theorem q4_cubic_three_dvd_mod5 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (h3 : 3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) :
    ¬5∣b ∧ ¬5∣c := by
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_dvd_exact ha hb h3 hab he
  have hc' : (c : ZMod 5)=(b : ZMod 5)+27*(r : ZMod 5)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hc
  have hq' : (c : ZMod 5)^2+(c : ZMod 5)*(b : ZMod 5)+(b : ZMod 5)^2=3*(s : ZMod 5)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hq
  have hA' : (a : ZMod 5)=3*(r : ZMod 5)*(s : ZMod 5) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 5)) hA
  have hprim : ¬ ((3*(r : ZMod 5)*(s : ZMod 5)=0) ∧ (b : ZMod 5)=0) := by
    rintro ⟨hrs,hb0⟩
    have ha0 : (a : ZMod 5)=0 := hA'.trans hrs
    have hh := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a 5).mp ha0)
      ((ZMod.natCast_eq_zero_iff b 5).mp hb0)
    rw [hab.gcd_eq_one] at hh
    exact (by decide : ¬5∣(1:ℕ)) hh
  have hf : ∀ R S B C : ZMod 5, C=B+27*R^4 →
       C^2+C*B+B^2=3*S^4 → ¬(3*R*S=0∧B=0) →
       ¬ (B=0 ∨ C=0) := by decide
  have hbc := hf _ _ _ _ hc' hq' hprim
  exact ⟨fun h => hbc (Or.inl ((ZMod.natCast_eq_zero_iff b 5).mpr h)),
    fun h => hbc (Or.inr ((ZMod.natCast_eq_zero_iff c 5).mpr h))⟩

#print axioms q4_cubic_three_free_mod5
#print axioms q4_cubic_three_dvd_mod5

/-- Positive multiples of exponents transport the prime restriction to original bases. -/
theorem q4_cubic_signature_mod5 {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hab : a.Coprime b) (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    ((¬3∣a) → ¬5∣a ∧ (5∣b ∨ 5∣c)) ∧
    ((3∣a) → ¬5∣b ∧ ¬5∣c) := by
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  have hp : Nat.Prime 5 := by decide
  constructor
  · intro h3
    have h3' : ¬3∣a^u := fun h => h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
    obtain ⟨hA,hBC⟩ := q4_cubic_three_free_mod5 (pow_pos ha _) (pow_pos hb _) h3'
      (Nat.Coprime.pow _ _ hab) hnew
    exact ⟨fun h => hA (dvd_pow h hu.ne'), hBC.imp hp.dvd_of_dvd_pow hp.dvd_of_dvd_pow⟩
  · intro h3
    obtain ⟨hB,hC⟩ := q4_cubic_three_dvd_mod5 (pow_pos ha _) (pow_pos hb _)
       (dvd_pow h3 hu.ne') (Nat.Coprime.pow _ _ hab) hnew
    exact ⟨fun h => hB (dvd_pow h hv.ne'),fun h => hC (dvd_pow h hw.ne')⟩

def Q4PrimeFiveSignature (a b c : ℕ) : Prop :=
    ((¬3∣a) → ¬5∣a ∧ (5∣b ∨ 5∣c)) ∧
    ((3∣a) → ¬5∣b ∧ ¬5∣c)

def Q4PrimeFiveRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w →
    ((x=4*u ∧ y=3*v ∧ z=3*w) → Q4PrimeFiveSignature a b c) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w) → Q4PrimeFiveSignature b a c)

theorem q4_prime_five_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q4PrimeFiveRestriction a b c x y z := by
  intro u v w hu hv hw
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact q4_cubic_signature_mod5 ha hb hu hv hw hab
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz⟩
    exact q4_cubic_signature_mod5 hb ha hu hv hw hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4ExactPrimeFive : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z →
    Q4PrimeFiveRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_odd_cubic_iff_prime_five :
    ExclusaoResidualDescidaQ4ExactOddCubic ↔ ExclusaoResidualDescidaQ4ExactPrimeFive := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho
      (q4_prime_five_restriction_of_solution ha hb hab hEq) hEq

#print axioms q4_cubic_signature_mod5
#print axioms Q4PrimeFiveSignature
#print axioms Q4PrimeFiveRestriction
#print axioms q4_prime_five_restriction_of_solution
#print axioms ExclusaoResidualDescidaQ4ExactPrimeFive
#print axioms residual_odd_cubic_iff_prime_five
end ATK.BealFermatDescent
