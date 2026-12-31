import ATK.BealQ4PrimeFive

namespace ATK.BealFermatDescent

/-- The primitive third-free branch cannot contain a prime in its quartic base
when both the square-three and nontrivial cube-root channels are absent. -/
theorem q4_three_free_quartic_base_support {p a b c : ℕ}
    (hp : p.Prime) (hsq : ∀ t : ZMod p, t^2 ≠ 3)
    (hcub : ∀ t : ZMod p, t^2+t+1 ≠ 0)
    (ha : 0<a) (hb : 0<b) (h3 : ¬3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) : ¬p∣a := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_free_exact ha hb h3 hab he
  intro hpa
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hpb := (ZMod.natCast_eq_zero_iff b p).mp h
    have hh := Nat.dvd_gcd hpa hpb
    rw [hab.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hAz : (a : ZMod p)=0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
  have hA' : (a : ZMod p)=(r : ZMod p)*(s : ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hA
  have hc' : (c : ZMod p)=(b : ZMod p)+(r : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hc
  have hq' : (c : ZMod p)^2+(c : ZMod p)*(b : ZMod p)+(b : ZMod p)^2=(s : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hq
  have hzero : (r : ZMod p)*(s : ZMod p)=0 := hA'.symm.trans hAz
  rcases mul_eq_zero.mp hzero with hr|hs
  · rw [hr,zero_pow (by decide : 4≠0),add_zero] at hc'
    apply hsq ((s : ZMod p)^2/(b : ZMod p))
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hb0)).mpr
    rw [hc'] at hq'
    linear_combination -hq'
  · rw [hs,zero_pow (by decide : 4≠0)] at hq'
    apply hcub ((c : ZMod p)/(b : ZMod p))
    field_simp
    linear_combination hq'

#print axioms q4_three_free_quartic_base_support

theorem q4_three_free_forbidden_17 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (h3 : ¬3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) : ¬17∣a :=
  q4_three_free_quartic_base_support (by decide : Nat.Prime 17)
    (by decide) (by decide) ha hb h3 hab he

theorem q4_three_free_forbidden_29 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (h3 : ¬3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) : ¬29∣a :=
  q4_three_free_quartic_base_support (by decide : Nat.Prime 29)
    (by decide) (by decide) ha hb h3 hab he

#print axioms q4_three_free_forbidden_17
#print axioms q4_three_free_forbidden_29

/-- No parity restriction: the divisible-by-three split itself gives
the fourth-power residue obstruction in either cubic base. -/
theorem q4_three_dvd_cubic_base_support {p a b c : ℕ}
    (hp : p.Prime) (hfour : ∀ t : ZMod p, t^4 ≠ 3)
    (ha : 0<a) (hb : 0<b) (h3 : 3∣a) (hab : a.Coprime b)
    (he : a^4+b^3=c^3) : ¬p∣b ∧ ¬p∣c := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_dvd_exact ha hb h3 hab he
  have h3nz : (3 : ZMod p) ≠ 0 := by
    intro h
    apply hfour 0
    simp [h]
  have hA' : (a : ZMod p)=3*(r : ZMod p)*(s : ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hA
  have hc' : (c : ZMod p)=(b : ZMod p)+27*(r : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hc
  have hq' : (c : ZMod p)^2+(c : ZMod p)*(b : ZMod p)+(b : ZMod p)^2=3*(s : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hq
  have hb_r : (b : ZMod p)=0 → (r : ZMod p) ≠ 0 := by
    intro hbz hrz
    have ha0 : (a : ZMod p)=0 := by rw [hA',hrz]; ring
    have hh := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha0)
      ((ZMod.natCast_eq_zero_iff b p).mp hbz)
    rw [hab.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have obs (hr : (r : ZMod p) ≠ 0) (hs : (s : ZMod p)^4=243*(r : ZMod p)^8) : False := by
    apply hfour ((s : ZMod p)/(3*(r : ZMod p)^2))
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero h3nz (pow_ne_zero _ hr)))).mpr
    rw [hs]
    ring
  constructor
  · intro hpb
    have hbz := (ZMod.natCast_eq_zero_iff b p).mpr hpb
    have hr := hb_r hbz
    rw [hbz,zero_add] at hc'
    rw [hc',hbz] at hq'
    apply obs hr
    apply mul_left_cancel₀ h3nz
    linear_combination -hq'
  · intro hpc
    have hcz := (ZMod.natCast_eq_zero_iff c p).mpr hpc
    have hr : (r : ZMod p) ≠ 0 := by
      intro hrz
      rw [hrz,zero_pow (by decide : 4≠0),mul_zero,add_zero,hcz] at hc'
      exact hb_r hc'.symm hrz
    have hbneg : (b : ZMod p)= -27*(r : ZMod p)^4 := by
      linear_combination hcz - hc'
    rw [hcz,hbneg] at hq'
    apply obs hr
    apply mul_left_cancel₀ h3nz
    linear_combination -hq'

#print axioms q4_three_dvd_cubic_base_support

/-- Simultaneous constraints transported to the uncompressed exponent data. -/
theorem q4_signature_unified_prime_support {p a b c u v w : ℕ}
    (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hab : a.Coprime b) (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    ((¬3∣a) → (∀ t : ZMod p, t^2 ≠ 3) → (∀ t : ZMod p, t^2+t+1 ≠ 0) → ¬p∣a) ∧
    ((3∣a) → (∀ t : ZMod p, t^4 ≠ 3) → ¬p∣b ∧ ¬p∣c) := by
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  constructor
  · intro h3 hs hc hpa
    have h3' : ¬3∣a^u := fun h => h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
    exact q4_three_free_quartic_base_support hp hs hc (pow_pos ha _) (pow_pos hb _)
      h3' (Nat.Coprime.pow _ _ hab) hnew (dvd_pow hpa hu.ne')
  · intro h3 hf
    obtain ⟨hB,hC⟩ := q4_three_dvd_cubic_base_support hp hf (pow_pos ha _) (pow_pos hb _)
      (dvd_pow h3 hu.ne') (Nat.Coprime.pow _ _ hab) hnew
    exact ⟨fun h => hB (dvd_pow h hv.ne'),fun h => hC (dvd_pow h hw.ne')⟩

#print axioms q4_signature_unified_prime_support

def Q4UnifiedPrimeSupport (a b c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    ((¬3∣a) → (∀ t : ZMod p, t^2 ≠ 3) → (∀ t : ZMod p, t^2+t+1 ≠ 0) → ¬p∣a) ∧
    ((3∣a) → (∀ t : ZMod p, t^4 ≠ 3) → ¬p∣b ∧ ¬p∣c)

def Q4UnifiedPrimeRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w →
    ((x=4*u ∧ y=3*v ∧ z=3*w) → Q4UnifiedPrimeSupport a b c) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w) → Q4UnifiedPrimeSupport b a c)

theorem q4_unified_prime_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q4UnifiedPrimeRestriction a b c x y z := by
  intro u v w hu hv hw
  constructor
  · rintro ⟨hx,hy,hz⟩ p hp
    exact q4_signature_unified_prime_support hp ha hb hu hv hw hab
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz⟩ p hp
    exact q4_signature_unified_prime_support hp hb ha hu hv hw hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4UnifiedPrime : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z →
    Q4PrimeFiveRestriction a b c x y z →
    Q4UnifiedPrimeRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_prime_five_iff_unified_prime :
    ExclusaoResidualDescidaQ4ExactPrimeFive ↔ ExclusaoResidualDescidaQ4UnifiedPrime := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho h5 _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho h5
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho h5 hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho h5
      (q4_unified_prime_restriction_of_solution ha hb hab hEq) hEq

#print axioms q4_unified_prime_restriction_of_solution
#print axioms residual_prime_five_iff_unified_prime
end ATK.BealFermatDescent
