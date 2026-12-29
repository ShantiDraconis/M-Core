import ATK.BealQ4FactorSplit

namespace ATK.BealFermatDescent

set_option maxHeartbeats 1500000

/-- Split the eighth-power part using only coprimality and exact divisibility. -/
theorem coprime_eighth_split {f g u : ℕ} (hf : 0<f) (hg : 0<g) (hu : 0<u)
    (hcop : f.Coprime g) (hfg : f*g=3888*u^8) :
    ∃ v w d e : ℕ, 0<v ∧ 0<w ∧ 0<d ∧ 0<e ∧
      v*w=u ∧ v.Coprime w ∧ d.Coprime e ∧
      f=d*v^8 ∧ g=e*w^8 ∧ d*e=3888 := by
  have hud : u∣f*g := by
    rw [hfg]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl u) (by decide : 8≠0)) _
  obtain ⟨v,w,hvf,hwg,hvw⟩ := Nat.dvd_mul.mp hud
  have hv : 0<v := by
    by_contra h
    have hz : v=0 := by omega
    simp [hz] at hvw
    omega
  have hw : 0<w := by
    by_contra h
    have hz : w=0 := by omega
    simp [hz] at hvw
    omega
  have hvwcop := (hcop.of_dvd_left hvf).of_dvd_right hwg
  have hv8 : v^8∣f := by
    apply (hcop.of_dvd_left hvf).pow_left 8 |>.dvd_of_dvd_mul_right
    rw [hfg,←hvw,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hw8 : w^8∣g := by
    apply (hcop.symm.of_dvd_left hwg).pow_left 8 |>.dvd_of_dvd_mul_left
    rw [hfg,←hvw,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨d,hd⟩ := hv8
  obtain ⟨e,he⟩ := hw8
  have hdpos : 0<d := by
    by_contra h
    have hz : d=0 := by omega
    simp [hz] at hd
    omega
  have hepos : 0<e := by
    by_contra h
    have hz : e=0 := by omega
    simp [hz] at he
    omega
  have hddiv : d∣f := by rw [hd]; exact dvd_mul_left _ _
  have hediv : e∣g := by rw [he]; exact dvd_mul_left _ _
  have hde : d*e=3888 := by
    apply Nat.mul_right_cancel (show 0<u^8 by positivity)
    calc
      d*e*u^8 = f*g := by rw [hd,he,←hvw,mul_pow]; ring
      _ = 3888*u^8 := hfg
  exact ⟨v,w,d,e,hv,hw,hdpos,hepos,hvw,hvwcop,(hcop.of_dvd_left hddiv).of_dvd_right hediv,
    by rw [hd,mul_comm],by rw [he,mul_comm],hde⟩

/-- A prime power dividing a coprime product is allocated entirely to one factor. -/
theorem prime_power_allocated {p n d e : ℕ} (hp : p.Prime)
    (hcop : d.Coprime e) (hdiv : p^n∣d*e) : p^n∣d ∨ p^n∣e := by
  obtain ⟨r,s,hr,hs,hrs⟩ := Nat.dvd_mul.mp hdiv
  have hrp : r∣p^n := by rw [←hrs]; exact dvd_mul_right _ _
  have hsp : s∣p^n := by rw [←hrs]; exact dvd_mul_left _ _
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hrp
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hsp
  by_cases hi0 : i=0
  · right
    rw [hi,hi0,pow_zero,one_mul] at hrs
    simpa [←hrs] using hs
  by_cases hj0 : j=0
  · left
    rw [hj,hj0,pow_zero,mul_one] at hrs
    simpa [←hrs] using hr
  have hpd : p∣d := dvd_trans (by rw [hi]; exact dvd_pow (dvd_refl p) hi0) hr
  have hpe : p∣e := dvd_trans (by rw [hj]; exact dvd_pow (dvd_refl p) hj0) hs
  have h := Nat.dvd_gcd hpd hpe
  rw [hcop.gcd_eq_one] at h
  exact False.elim (hp.not_dvd_one h)

theorem coefficient_allocations {d e : ℕ} (hd : 0<d) (he : 0<e)
    (hcop : d.Coprime e) (hde : d*e=3888) :
    (d=1 ∧ e=3888) ∨ (d=16 ∧ e=243) ∨
    (d=243 ∧ e=16) ∨ (d=3888 ∧ e=1) := by
  have h16 : 16∣d ∨ 16∣e := prime_power_allocated (p:=2) (n:=4)
    (by decide) hcop (by rw [hde]; decide)
  have h243 : 243∣d ∨ 243∣e := prime_power_allocated (p:=3) (n:=5)
    (by decide) hcop (by rw [hde]; decide)
  rcases h16 with h16|h16 <;> rcases h243 with h243|h243
  · have h : 3888∣d := (by decide : Nat.Coprime 16 243).mul_dvd_of_dvd_of_dvd h16 h243
    have hdle : d≤3888 := by nlinarith
    have hge := Nat.le_of_dvd hd h
    have hEq : d=3888 := by omega
    right; right; right
    exact ⟨hEq,by rw [hEq] at hde; omega⟩
  · have hdge := Nat.le_of_dvd hd h16
    have hege := Nat.le_of_dvd he h243
    right; left
    constructor <;> nlinarith
  · have hdge := Nat.le_of_dvd hd h243
    have hege := Nat.le_of_dvd he h16
    right; right; left
    constructor <;> nlinarith
  · have h : 3888∣e := (by decide : Nat.Coprime 16 243).mul_dvd_of_dvd_of_dvd h16 h243
    have hele : e≤3888 := by nlinarith
    have hge := Nat.le_of_dvd he h
    have hEq : e=3888 := by omega
    left
    exact ⟨by rw [hEq] at hde; omega,hEq⟩

#print axioms coprime_eighth_split
#print axioms prime_power_allocated
#print axioms coefficient_allocations

/-- The mixed coefficient allocation is impossible modulo 16 for odd s. -/
theorem mixed_coefficients_mod16 {v w s : ℕ} (hs : s%2=1)
    (heq : 16*v^8+243*w^8=s^2) : False := by
  have h : ∀ x y : Fin 16, x.val%2=1 →
      (243*y.val^8)%16 ≠ (x.val^2)%16 := by decide
  have hm := congrArg (fun n : ℕ => n%16) heq
  have h0 : (16*v^8)%16=0 := by omega
  rw [Nat.add_mod,h0,zero_add,Nat.mod_mod] at hm
  have hs' : (s%16)%2=1 := by omega
  have h' := h ⟨s%16,Nat.mod_lt _ (by decide)⟩ ⟨w%16,Nat.mod_lt _ (by decide)⟩ hs'
  apply h'
  change (243*(w%16)^8)%16=((s%16)^2)%16
  rw [←Nat.pow_mod]
  rw [Nat.mul_mod 243 ((w%16)^8),←Nat.pow_mod]
  exact (Nat.mul_mod 243 (w^8) 16).symm.trans hm

/-- In the genuine cubic-even branch the two allocations with separated
2-adic and 3-adic coefficients are impossible. -/
theorem q4_eighth_coefficients_same_side {f g u s : ℕ}
    (hf : 0<f) (hg : 0<g) (hu : 0<u)
    (hcop : f.Coprime g) (hfg : f*g=3888*u^8)
    (hs : s.Coprime 6) (hsum : f+g=s^2) :
    ∃ v w : ℕ, 0<v ∧ 0<w ∧ v*w=u ∧ v.Coprime w ∧
      ((f=v^8 ∧ g=3888*w^8) ∨ (f=3888*v^8 ∧ g=w^8)) := by
  obtain ⟨v,w,d,e,hv,hw,hd,he,hvw,hvwc,hdec,hf',hg',hde⟩ :=
    coprime_eighth_split hf hg hu hcop hfg
  have hsodd : s%2=1 := by
    by_contra hn
    have hh := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣s)
      (by decide : 2∣6)
    rw [hs.gcd_eq_one] at hh
    norm_num at hh
  rcases coefficient_allocations hd he hdec hde with h|h|h|h
  · exact ⟨v,w,hv,hw,hvw,hvwc,Or.inl ⟨by rw [hf',h.1,one_mul],by rw [hg',h.2]⟩⟩
  · exfalso
    apply mixed_coefficients_mod16 hsodd (v:=v) (w:=w)
    simpa [hf',hg',h.1,h.2] using hsum
  · exfalso
    apply mixed_coefficients_mod16 hsodd (v:=w) (w:=v)
    simpa [hf',hg',h.1,h.2,add_comm] using hsum
  · exact ⟨v,w,hv,hw,hvw,hvwc,Or.inr ⟨by rw [hf',h.1],by rw [hg',h.2,one_mul]⟩⟩

#print axioms mixed_coefficients_mod16
#print axioms q4_eighth_coefficients_same_side

/-- Three positive parameters replace (u,s,f,g); both coefficient
allocations are explicit and no choice of a zero branch is implicit. -/
def CubicEvenEighthParameters (a b c : ℕ) : Prop :=
  ∃ v w s : ℕ, 0<v ∧ 0<w ∧ v.Coprime w ∧ 0<s ∧ s.Coprime 6 ∧
    a=6*(v*w)*s ∧ c=b+432*(v*w)^4 ∧
    ((v^8+3888*w^8=s^2 ∧ 3888*w^8=v^8+b+216*(v*w)^4) ∨
     (3888*v^8+w^8=s^2 ∧ w^8=3888*v^8+b+216*(v*w)^4))

theorem q4_cubic_eighth_iff {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b) :
    a^4+b^3=c^3 ↔ CubicEvenEighthParameters a b c := by
  constructor
  · intro heq
    obtain ⟨u,s,f,g,hu,hs,hsc,hA,hC,hf,hg,_,hcop,hSum,hDiff,hProd⟩ :=
      q4_cubic_coprime_factor_split ha hb ha2 hab heq
    obtain ⟨v,w,hv,hw,hvw,hvwc,halloc⟩ :=
      q4_eighth_coefficients_same_side hf hg hu hcop hProd hsc hSum
    refine ⟨v,w,s,hv,hw,hvwc,hs,hsc,by rwa [hvw],by rwa [hvw],?_⟩
    rcases halloc with ⟨hf',hg'⟩|⟨hf',hg'⟩
    · left
      exact ⟨by simpa [hf',hg'] using hSum,by simpa [hf',hg',hvw] using hDiff⟩
    · right
      exact ⟨by simpa [hf',hg'] using hSum,by simpa [hf',hg',hvw] using hDiff⟩
  · rintro ⟨v,w,s,hv,hw,_,hs,hsc,hA,hC,halloc⟩
    apply (q4_cubic_even_iff ha hb ha2 hab).mpr
    refine ⟨v*w,s,by positivity,hs,hsc,hA,hC,?_⟩
    have hidentity (f g : ℕ)
        (hSum : f+g=s^2) (hDiff : g=f+b+216*(v*w)^4)
        (hProd : f*g=3888*(v*w)^8) :
        s^4=b^2+432*b*(v*w)^4+62208*(v*w)^8 := by
      have h1 := congrArg (fun n : ℕ => n*n) hSum
      have h2 := congrArg (fun n : ℕ => n*n) hDiff
      nlinarith [h1,h2,hProd]
    rcases halloc with ⟨hSum,hDiff⟩|⟨hSum,hDiff⟩
    · exact hidentity (v^8) (3888*w^8) hSum hDiff (by ring)
    · exact hidentity (3888*v^8) (w^8) hSum hDiff (by ring)

theorem q4_cubic_signature_eighth {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicEvenEighthParameters (a^u) (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  exact (q4_cubic_eighth_iff (pow_pos ha _) (pow_pos hb _) hA2
    (Nat.Coprime.pow _ _ hab)).mp hnew

def Q4CubicEighthRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      CubicEvenEighthParameters (a^u) (b^v) (c^w)) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      CubicEvenEighthParameters (b^u) (a^v) (c^w))

theorem q4_cubic_eighth_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicEighthRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    exact q4_cubic_signature_eighth ha hb hu h2 hab (by rw [←hx,←hy,←hz]; exact heq)
  · rintro ⟨hy,hx,hz,h2⟩
    exact q4_cubic_signature_eighth hb ha hu h2 hab.symm (by rw [←hx,←hy,←hz,add_comm]; exact heq)

def ExclusaoResidualDescidaQ4ExactEighth : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_factor_iff_eighth :
    ExclusaoResidualDescidaQ4ExactFactor ↔ ExclusaoResidualDescidaQ4ExactEighth := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth _ heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth
      (q4_cubic_factor_restriction_of_solution ha hb hab heq) heq
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth _ heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth
      (q4_cubic_eighth_restriction_of_solution ha hb hab heq) heq

#print axioms q4_cubic_eighth_iff
#print axioms q4_cubic_signature_eighth
#print axioms q4_cubic_eighth_restriction_of_solution
#print axioms residual_factor_iff_eighth

end ATK.BealFermatDescent
