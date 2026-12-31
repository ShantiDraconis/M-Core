import ATK.BealQ4ExactLeaf20261231

namespace ATK.BealFermatDescent

/-- Independent modulus-five saturation for an even lift of both cubic
bases in the third-divisible branch. The primitive condition is needed
exactly to exclude simultaneous vanishing of the product and first base. -/
theorem q4_even_lift_mod5_table :
    ∀ R S B C : ZMod 5, C^2=B^2+27*R^4 →
      (C^2)^2+C^2*B^2+(B^2)^2=3*S^4 →
      ¬(3*R*S=0 ∧ B^2=0) → R=0 := by decide

/-- A third lift gives a distinct saturation modulo seven. -/
theorem q4_third_lift_mod7_table :
    ∀ R S B C : ZMod 7, C^3=B^3+27*R^4 →
      (C^3)^2+C^3*B^3+(B^3)^2=3*S^4 →
      ¬(3*R*S=0 ∧ B^3=0) → R=0 := by decide

/-- Parametric finite-field producer shared by any exact table of this shape.
It retains the factor r and the entire fourth-power increment. -/
theorem q4_lift_support_of_table {p m a b c u v w : ℕ}
    (hp : p.Prime)
    (htable : ∀ R S B C : ZMod p, C^m=B^m+27*R^4 →
      (C^m)^2+C^m*B^m+(B^m)^2=3*S^4 →
      ¬(3*R*S=0 ∧ B^m=0) → R=0)
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (h3 : 3∣a) (hab : a.Coprime b) (hvm : m∣v) (hwm : m∣w)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    p∣a ∧ ∃ k : ℕ, c^w=b^v+27*p^4*k^4 := by
  obtain ⟨j,hj⟩ := hvm
  obtain ⟨k,hk⟩ := hwm
  have hB : b^v=(b^j)^m := by rw [hj,←pow_mul,mul_comm]
  have hC : c^w=(c^k)^m := by rw [hk,←pow_mul,mul_comm]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_dvd_exact (pow_pos ha _) (pow_pos hb _)
    (dvd_pow h3 hu.ne') (Nat.Coprime.pow _ _ hab) hnew
  have hc' : (((c^k : ℕ) : ZMod p)^m)=((b^j : ℕ) : ZMod p)^m+27*(r : ZMod p)^4 := by
    rw [←Nat.cast_pow,←Nat.cast_pow,←hB,←hC]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hc
  have hBcast : ((b^j : ℕ) : ZMod p)^m=((b^v : ℕ) : ZMod p) := by rw [←Nat.cast_pow,←hB]
  have hCcast : ((c^k : ℕ) : ZMod p)^m=((c^w : ℕ) : ZMod p) := by rw [←Nat.cast_pow,←hC]
  have hq' : (((c^k : ℕ) : ZMod p)^m)^2+
      ((c^k : ℕ) : ZMod p)^m*((b^j : ℕ) : ZMod p)^m+
      (((b^j : ℕ) : ZMod p)^m)^2=3*(s : ZMod p)^4 := by
    rw [hBcast,hCcast]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hq
  have hprim : ¬(3*(r : ZMod p)*(s : ZMod p)=0 ∧ ((b^j : ℕ) : ZMod p)^m=0) := by
    rintro ⟨hrs,hbj⟩
    have ha' : ((a^u : ℕ) : ZMod p)=3*(r : ZMod p)*(s : ZMod p) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hA
    rw [←Nat.cast_pow,←hB] at hbj
    have hpA := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff (a^u) p).mp (ha'.trans hrs))
    have hpB := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff (b^v) p).mp hbj)
    have h := Nat.dvd_gcd hpA hpB
    rw [hab.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have hrz := htable (r : ZMod p) (s : ZMod p) ((b^j : ℕ) : ZMod p) ((c^k : ℕ) : ZMod p) hc' hq' hprim
  have hpr := (ZMod.natCast_eq_zero_iff r p).mp hrz
  have hpa : p∣a := hp.dvd_of_dvd_pow (by rw [hA]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpr _) _)
  obtain ⟨t,ht⟩ := hpr
  exact ⟨hpa,t,by rw [hc,ht]; ring⟩

theorem q4_even_lift_prime5 {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (h3 : 3∣a) (hab : a.Coprime b) (hve : 2∣v) (hwe : 2∣w)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    5∣a ∧ ∃ k : ℕ, c^w=b^v+16875*k^4 :=
  q4_lift_support_of_table (by decide : Nat.Prime 5)
    q4_even_lift_mod5_table ha hb hu h3 hab hve hwe he

theorem q4_third_lift_prime7 {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (h3 : 3∣a) (hab : a.Coprime b) (hve : 3∣v) (hwe : 3∣w)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    7∣a ∧ ∃ k : ℕ, c^w=b^v+64827*k^4 :=
  q4_lift_support_of_table (by decide : Nat.Prime 7)
    q4_third_lift_mod7_table ha hb hu h3 hab hve hwe he

#print axioms q4_even_lift_mod5_table
#print axioms q4_third_lift_mod7_table
#print axioms q4_lift_support_of_table
#print axioms q4_even_lift_prime5
#print axioms q4_third_lift_prime7


/-- In the third-free split, an even first cubic lift expresses the second
cubic base as a sum of two coprime squares. Every prime where -1 is a
nonsquare is excluded from the output base, without any bound on p. -/
theorem q4_three_free_even_lift_output_support {p a b c u v w : ℕ}
    (hp : p.Prime) (hns : ∀ t : ZMod p, t^2 ≠ -1)
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hw : 0<w)
    (h3 : ¬3∣a) (hab : a.Coprime b) (hve : 2∣v)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) : ¬p∣c := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := hve
  have hB : b^v=(b^j)^2 := by rw [hj,←pow_mul,mul_comm]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  have h3' : ¬3∣a^u := fun h => h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  obtain ⟨r,s,_,_,hc,_,hA⟩ := q4_cubic_three_free_exact (pow_pos ha _) (pow_pos hb _)
    h3' (Nat.Coprime.pow _ _ hab) hnew
  intro hpc
  have hcz := (ZMod.natCast_eq_zero_iff (c^w) p).mpr (dvd_pow hpc hw.ne')
  have hc' : ((c^w : ℕ) : ZMod p)=((b^j : ℕ) : ZMod p)^2+(r : ZMod p)^4 := by
    rw [←Nat.cast_pow,←hB]
    simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod p)) hc
  have hr : (r : ZMod p)≠0 := by
    intro hz
    rw [hcz,hz,zero_pow (by decide : 4≠0),add_zero] at hc'
    have hbpow : ((b^v : ℕ) : ZMod p)=0 := by rw [hB,Nat.cast_pow,←hc']
    have hpb := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff (b^v) p).mp hbpow)
    have hpr := (ZMod.natCast_eq_zero_iff r p).mp hz
    have hpa : p∣a := hp.dvd_of_dvd_pow (by rw [hA]; exact dvd_mul_of_dvd_left hpr _)
    have h := Nat.dvd_gcd hpa hpb
    rw [hab.gcd_eq_one] at h
    exact hp.not_dvd_one h
  apply hns (((b^j : ℕ) : ZMod p)/(r : ZMod p)^2)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hr))).mpr
  rw [hcz] at hc'
  linear_combination -hc'

theorem q4_three_free_even_lift_no7 {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hw : 0<w)
    (h3 : ¬3∣a) (hab : a.Coprime b) (hve : 2∣v)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) : ¬7∣c :=
  q4_three_free_even_lift_output_support (by decide : Nat.Prime 7)
    (by decide) ha hb hu hw h3 hab hve he

#print axioms q4_three_free_even_lift_output_support
#print axioms q4_three_free_even_lift_no7


def Q4CubicLiftSupport (a b c v w : ℕ) : Prop :=
  ((3∣a) → (2∣v) → (2∣w) → 5∣a ∧ ∃ k : ℕ, c^w=b^v+16875*k^4) ∧
  ((3∣a) → (3∣v) → (3∣w) → 7∣a ∧ ∃ k : ℕ, c^w=b^v+64827*k^4) ∧
  ((¬3∣a) → (2∣v) → ∀ p : ℕ, p.Prime → (∀ t : ZMod p, t^2 ≠ -1) → ¬p∣c)

def Q4CubicLiftSupportRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w →
    ((x=4*u ∧ y=3*v ∧ z=3*w) → Q4CubicLiftSupport a b c v w) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w) → Q4CubicLiftSupport b a c v w)

theorem q4_cubic_lift_support_of_solution {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hw : 0<w) (hab : a.Coprime b)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) : Q4CubicLiftSupport a b c v w := by
  refine ⟨fun h3 hv hw' => q4_even_lift_prime5 ha hb hu h3 hab hv hw' he,
    fun h3 hv hw' => q4_third_lift_prime7 ha hb hu h3 hab hv hw' he, ?_⟩
  intro h3 hv p hp hns
  exact q4_three_free_even_lift_output_support hp hns ha hb hu hw h3 hab hv he

theorem q4_cubic_lift_support_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q4CubicLiftSupportRestriction a b c x y z := by
  intro u v w hu hv hw
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact q4_cubic_lift_support_of_solution ha hb hu hw hab
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz⟩
    exact q4_cubic_lift_support_of_solution hb ha hu hw hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4ExactLiftSupport : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z →
    Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z → a^x+b^y ≠ c^z

theorem exact_leaf_iff_lift_support :
    ExclusaoResidualDescidaQ4ExactLeaf ↔ ExclusaoResidualDescidaQ4ExactLiftSupport := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf hel hup
      (q4_cubic_lift_support_restriction_of_solution ha hb hab hEq) hEq

theorem descent_iff_lift_support : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaQ4ExactLiftSupport :=
  descent_iff_exact_leaf.trans exact_leaf_iff_lift_support

/-- The tuple (1,60,119;4,6,6) passes all previous leaf filters but
the new output support excludes it (7|119). This is a strict
reduction of the candidate domain, not an equation solution. -/
theorem strict_lift_residual_domain_example :
    (0 < (1:ℕ) ∧ 0 < (60:ℕ) ∧ 0 < (119:ℕ) ∧ 2 < (4:ℕ) ∧ 2 < (6:ℕ) ∧ 2 < (6:ℕ)) ∧
    (¬ 3∣Nat.gcd 4 (Nat.gcd 6 6) ∧ ¬ 4∣Nat.gcd 4 (Nat.gcd 6 6)) ∧
    (¬ (4∣(4:ℕ) ∧ 4∣(6:ℕ) ∧ 2∣(6:ℕ)) ∧
     ¬ (4∣(4:ℕ) ∧ 2∣(6:ℕ) ∧ 4∣(6:ℕ)) ∧
     ¬ (2∣(4:ℕ) ∧ 4∣(6:ℕ) ∧ 4∣(6:ℕ))) ∧
    Nat.Coprime 1 60 ∧ Q4PrimeRestriction 1 60 4 6 6 ∧
    Q4CubicExactRestrictionFourthNonresidue 1 60 119 4 6 6 ∧
    Q4CubicEighthRestriction 1 60 119 4 6 6 ∧
    Q4CubicBothThirdRestriction 1 60 119 4 6 6 ∧
    Q4OddCubicRestriction 1 60 119 4 6 6 ∧
    Q4PrimeFiveRestriction 1 60 119 4 6 6 ∧
    Q4EvenLiftRestriction 1 60 119 4 6 6 ∧
    Q4UnifiedPrimeRestriction 1 60 119 4 6 6 ∧
    ¬ Q4CubicLiftSupportRestriction 1 60 119 4 6 6 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ _
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · exact False.elim ((by decide : ¬4∣(6:ℕ)) h.1)
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu
    constructor <;> intro h
    · exact False.elim ((by decide : ¬2∣(1:ℕ)) h.2.2.2)
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · have hV : v=2 := by omega
      have hW : w=2 := by omega
      subst v; subst w
      unfold Q4OddCubicSignature
      decide
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · unfold Q4PrimeFiveSignature
      decide
    · omega
  · intro u v w hu hv hw hve hwe
    constructor <;> intro h
    · decide
    · omega
  · intro u v w hu hv hw
    constructor <;> intro h
    · intro p hp
      refine ⟨fun _ _ _ => hp.not_dvd_one, ?_⟩
      intro h3 _
      exact False.elim ((by decide : ¬3∣(1:ℕ)) h3)
    · omega
  · intro h
    have hs := (h 1 2 2 (by decide) (by decide) (by decide)).1 (by decide)
    exact (hs.2.2 (by decide) (by decide) 7 (by decide) (by decide)) (by decide)

#print axioms q4_cubic_lift_support_of_solution
#print axioms q4_cubic_lift_support_restriction_of_solution
#print axioms exact_leaf_iff_lift_support
#print axioms descent_iff_lift_support
#print axioms strict_lift_residual_domain_example

end ATK.BealFermatDescent
