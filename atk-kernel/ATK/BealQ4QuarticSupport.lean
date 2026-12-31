import ATK.BealFermatDescent

/-! Fourth-power support is a stronger arithmetic test for the actual primitive even-fourth cubic branch. -/
namespace ATK.BealFermatDescent

theorem q4_cubic_nonfourth_three_support {p a b c : ℕ}
    (hp : p.Prime) (hns : ∀ t : ZMod p, t^4 ≠ 3)
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : ¬p∣b ∧ ¬p∣c := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,s,_,_,_,hA,hC,hS⟩ := q4_cubic_even_exact ha hb ha2 hab heq
  have hC' : (c : ZMod p)=(b : ZMod p)+432*(u : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hC
  have hS' : (s : ZMod p)^4=(b : ZMod p)^2+432*(b : ZMod p)*(u : ZMod p)^4+
      62208*(u : ZMod p)^8 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hS
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    apply hns 0
    rw [h]
    ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply hns 1
    calc (1 : ZMod p)^4 = 1 := by ring
      _ = 3 := by linear_combination -h
  have h12 : (12 : ZMod p) ≠ 0 := by
    have hh : (12 : ZMod p) = 2^2*3 := by norm_num
    rw [hh]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  have obstruction (hu : (u : ZMod p) ≠ 0)
      (hpow : (s : ZMod p)^4=62208*(u : ZMod p)^8) : False := by
    have hd : (12*(u : ZMod p)^2) ≠ 0 := mul_ne_zero h12 (pow_ne_zero _ hu)
    apply hns ((s : ZMod p)/(12*(u : ZMod p)^2))
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    calc (s : ZMod p)^4 = 62208*(u : ZMod p)^8 := hpow
      _ = 3*(12*(u : ZMod p)^2)^4 := by ring
  have hbN : ¬p∣b := by
    intro hpb
    have hbz : (b : ZMod p)=0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
    have hu : (u : ZMod p) ≠ 0 := by
      intro huz
      have hpu : p∣u := (ZMod.natCast_eq_zero_iff u p).mp huz
      have hpa : p∣a := by
        rw [hA]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu _) _
      have h := Nat.dvd_gcd hpa hpb
      rw [hab.gcd_eq_one] at h
      exact hp.not_dvd_one h
    exact obstruction hu (by simpa [hbz] using hS')
  refine ⟨hbN,?_⟩
  intro hpc
  have hcz : (c : ZMod p)=0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
  have hu : (u : ZMod p) ≠ 0 := by
    intro huz
    have hbz : (b : ZMod p)=0 := by simpa [huz,hcz] using hC'.symm
    exact hbN ((ZMod.natCast_eq_zero_iff b p).mp hbz)
  have hbneg : (b : ZMod p) = -432*(u : ZMod p)^4 := by
    linear_combination -hC' + hcz
  rw [hbneg] at hS'
  apply obstruction hu
  calc (s : ZMod p)^4 =
      (-432*(u : ZMod p)^4)^2+432*(-432*(u : ZMod p)^4)*(u : ZMod p)^4+
        62208*(u : ZMod p)^8 := hS'
    _ = 62208*(u : ZMod p)^8 := by ring

#print axioms q4_cubic_nonfourth_three_support

/-- The prime 37 passes the earlier quadratic test but fails the fourth-power test. -/
theorem three_square_but_not_fourth_mod37 :
    (∃ t : ZMod 37, t^2 = 3) ∧ (∀ t : ZMod 37, t^4 ≠ 3) := by
  constructor
  · exact ⟨15, by decide⟩
  · decide

theorem q4_cubic_forbidden_37 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : ¬37∣b ∧ ¬37∣c :=
  q4_cubic_nonfourth_three_support (by decide : Nat.Prime 37)
    three_square_but_not_fourth_mod37.2 ha hb ha2 hab heq

#print axioms three_square_but_not_fourth_mod37
#print axioms q4_cubic_forbidden_37

def CubicFourthNonresidueSupport (b c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ t : ZMod p, t^4 ≠ 3) → ¬p∣b ∧ ¬p∣c

theorem q4_cubic_signature_fourth_nonresidue_support
    {a b c u v w : ℕ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicFourthNonresidueSupport (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  intro p hp hns
  exact q4_cubic_nonfourth_three_support hp hns
    (pow_pos ha _) (pow_pos hb _) hA2 (Nat.Coprime.pow _ _ hab) hnew

#print axioms q4_cubic_signature_fourth_nonresidue_support

def Q4CubicExactRestrictionFourthNonresidue (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      (CubicEvenExactParameters (a^u) (b^v) (c^w) ∧ CubicFourthNonresidueSupport (b^v) (c^w))) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      (CubicEvenExactParameters (b^u) (a^v) (c^w) ∧ CubicFourthNonresidueSupport (a^v) (c^w)))

theorem q4_cubic_restriction_of_solutionFourthNonresidue {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicExactRestrictionFourthNonresidue a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    have hnew : a^(4*u)+b^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz]; exact heq
    exact ⟨q4_cubic_even_signature_exact ha hb hu h2 hab hnew,
      q4_cubic_signature_fourth_nonresidue_support ha hb hu h2 hab hnew⟩
  · rintro ⟨hy,hx,hz,h2⟩
    have hnew : b^(4*u)+a^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz,add_comm]; exact heq
    exact ⟨q4_cubic_even_signature_exact hb ha hu h2 hab.symm hnew,
      q4_cubic_signature_fourth_nonresidue_support hb ha hu h2 hab.symm hnew⟩

/-- The previous residual with actual numerical constraints replacing
    a branch-independent exclusion obligation. -/
def ExclusaoResidualDescidaQ4ExactFourthNonresidue : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z → a^x+b^y ≠ c^z

theorem residual_q4_iff_exactFourthNonresidue :
    ExclusaoResidualDescidaQ4Filtered ↔ ExclusaoResidualDescidaQ4ExactFourthNonresidue := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
      (q4_cubic_restriction_of_solutionFourthNonresidue ha hb hab heq) heq

#print axioms q4_cubic_restriction_of_solutionFourthNonresidue
#print axioms residual_q4_iff_exactFourthNonresidue


end ATK.BealFermatDescent
