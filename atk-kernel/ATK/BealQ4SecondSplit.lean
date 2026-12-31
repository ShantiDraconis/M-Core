import ATK.BealQ4EighthSplit

namespace ATK.BealFermatDescent
set_option maxHeartbeats 1500000

/-- Exact second coprime split. The odd eighth-power base is coprime
to the coefficient and to the other base, as in the first split. -/
theorem q4_second_split {v w s : ℕ}
    (hw : 0<w) (hc : (v^8).Coprime (3888*w^8))
    (hs : s%2=1) (he : v^8+3888*w^8=s^2) :
    ∃ A B : ℕ, 0<A ∧ 0<B ∧ A.Coprime B ∧
      A+B=s ∧ B=A+v^4 ∧ A*B=972*w^8 := by
  have hvodd : v%2=1 := by
    by_contra h
    have h2 : 2∣v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := Nat.dvd_gcd (dvd_pow h2 (by decide : 8≠0))
      (dvd_mul_of_dvd_left (by decide : 2∣3888) (w^8))
    rw [hc.gcd_eq_one] at h
    norm_num at h
  have hv4odd : (v^4)%2=1 := by rw [Nat.pow_mod,hvodd]
  have hlt : v^4<s := by
    by_contra h
    have hle : s≤v^4 := by omega
    have hsq := Nat.pow_le_pow_left hle 2
    rw [←pow_mul] at hsq
    norm_num at hsq
    have hp : 0<3888*w^8 := by positivity
    omega
  let A := (s-v^4)/2
  let B := A+v^4
  have hsum : A+B=s := by dsimp [B,A]; omega
  have hdiff : B=A+v^4 := rfl
  have hA : 0<A := by dsimp [A]; omega
  have hB : 0<B := by dsimp [B]; omega
  have hprod : A*B=972*w^8 := by
    have hi : (v^4)^2=v^8 := by rw [←pow_mul]
    nlinarith [congrArg (fun n : ℕ => n*n) hsum,
      congrArg (fun n : ℕ => n*n) hdiff,he,hi]
  have hab : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hd := Nat.dvd_sub hpb hpa
    have hh : B-A=v^4 := by omega
    rw [hh] at hd
    have hpv : p∣v^8 := dvd_pow (hp.dvd_of_dvd_pow hd) (by decide : 8≠0)
    have hpw : p∣972*w^8 := by rw [←hprod]; exact dvd_mul_of_dvd_left hpa _
    have hn : 3888*w^8=4*(972*w^8) := by ring
    have hpw' : p∣3888*w^8 := by rw [hn]; exact dvd_mul_of_dvd_right hpw _
    have h := Nat.dvd_gcd hpv hpw'
    rw [hc.gcd_eq_one] at h
    exact hp.not_dvd_one h
  exact ⟨A,B,hA,hB,hab,hsum,hdiff,hprod⟩

#print axioms q4_second_split

/-- Independently of s, the two half factors have exactly two possible
oriented allocations of their eighth-power and constant parts. -/
theorem q4_second_allocations {A B v w : ℕ}
    (hA : 0<A) (hB : 0<B) (hw : 0<w) (hc : A.Coprime B)
    (hv : v%2=1) (hdiff : B=A+v^4) (hprod : A*B=972*w^8) :
    ∃ r t : ℕ, 0<r ∧ 0<t ∧ r*t=w ∧ r.Coprime t ∧
    ((A=972*r^8 ∧ B=t^8 ∧ r%2=0 ∧ t%2=1) ∨
     (A=243*r^8 ∧ B=4*t^8 ∧ r%2=1 ∧ t%2=1)) := by
  have hpow : v^4%16=1 := by
    rw [Nat.pow_mod]
    have h : ∀ x : Fin 16, x.val%2=1 → x.val^4%16=1 := by decide
    exact h ⟨v%16,Nat.mod_lt _ (by decide)⟩ (by change v%16%2=1; omega)
  have hmod : B%16=(A%16+1)%16 := by
    rw [hdiff,Nat.add_mod,hpow]
  have eighth (x : ℕ) : x^8%16=if x%2=0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have h : ∀ x : Fin 16, x.val^8%16=if x.val%2=0 then 0 else 1 := by decide
    simpa only [Nat.mod_mod_of_dvd x (by decide : 2∣16)] using
      h ⟨x%16,Nat.mod_lt _ (by decide)⟩
  by_cases ha : A%2=0
  · have hb : B%2=1 := by
      rw [hdiff,Nat.add_mod,Nat.pow_mod,ha,hv]
    have h4B : Nat.Coprime 4 B := by
      apply Nat.coprime_of_dvd
      intro p hp hd hb'
      have h : p∣2^2 := by norm_num; exact hd
      have hp2 := hp.dvd_of_dvd_pow h
      have hEq : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2 |>.resolve_left hp.ne_one
      rw [hEq,Nat.dvd_iff_mod_eq_zero,hb] at hb'
      contradiction
    have hcop : (4*A).Coprime B := h4B.mul_left hc
    have hp : (4*A)*B=3888*w^8 := by nlinarith
    obtain ⟨r,t,d,e,hr,ht,hd,he,hrt,hrtc,hdec,hf,hg,hde⟩ :=
      coprime_eighth_split (by positivity) hB hw hcop hp
    have hdf : (d*r^8)%4=0 := by rw [←hf]; omega
    have hBodd : (e*t^8)%2=1 := by rwa [←hg]
    rcases coefficient_allocations hd he hdec hde with h|h|h|h
    · have heven : (3888*t^8)%2=0 := by omega
      rw [h.2,heven] at hBodd
      contradiction
    · have hAeq : A=4*r^8 := by rw [h.1] at hf; omega
      have hBeq : B=243*t^8 := by rw [hg,h.2]
      have ha' := eighth r
      have hb' := eighth t
      rw [hAeq,hBeq,Nat.mul_mod 243,Nat.mul_mod 4,ha',hb'] at hmod
      split at hmod <;> split at hmod <;> norm_num at hmod
    · have heven : (16*t^8)%2=0 := by omega
      rw [h.2,heven] at hBodd
      contradiction
    · have hAeq : A=972*r^8 := by rw [h.1] at hf; omega
      have hBeq : B=t^8 := by rw [hg,h.2,one_mul]
      have ha' := eighth r
      have hb' := eighth t
      rw [hAeq,hBeq,Nat.mul_mod 972,ha',hb'] at hmod
      have hro : r%2=0 := by by_contra hn; simp [hn] at hmod; split at hmod <;> norm_num at hmod
      have hto : t%2=1 := by
        by_contra hn
        have ht0 : t%2=0 := by omega
        simp [hro,ht0] at hmod
      exact ⟨r,t,hr,ht,hrt,hrtc,Or.inl ⟨hAeq,hBeq,hro,hto⟩⟩
  · have haodd : A%2=1 := by omega
    have h4A : Nat.Coprime A 4 := by
      apply Nat.coprime_of_dvd
      intro p hp ha' hd
      have h : p∣2^2 := by norm_num; exact hd
      have hp2 := hp.dvd_of_dvd_pow h
      have hEq : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2 |>.resolve_left hp.ne_one
      rw [hEq,Nat.dvd_iff_mod_eq_zero,haodd] at ha'
      contradiction
    have hcop : A.Coprime (4*B) := h4A.mul_right hc
    have hp : A*(4*B)=3888*w^8 := by nlinarith
    obtain ⟨r,t,d,e,hr,ht,hd,he,hrt,hrtc,hdec,hf,hg,hde⟩ :=
      coprime_eighth_split hA (by positivity) hw hcop hp
    have hAodd : (d*r^8)%2=1 := by rwa [←hf]
    rcases coefficient_allocations hd he hdec hde with h|h|h|h
    · have hAeq : A=r^8 := by rw [hf,h.1,one_mul]
      have hBeq : B=972*t^8 := by rw [h.2] at hg; omega
      rw [hAeq,hBeq,Nat.mul_mod 972,eighth r,eighth t] at hmod
      split at hmod <;> split at hmod <;> norm_num at hmod
    · have heven : (16*r^8)%2=0 := by omega
      rw [h.1,heven] at hAodd
      contradiction
    · have hAeq : A=243*r^8 := by rw [hf,h.1]
      have hBeq : B=4*t^8 := by rw [h.2] at hg; omega
      rw [hAeq,hBeq,Nat.mul_mod 243,Nat.mul_mod 4,eighth r,eighth t] at hmod
      have hro : r%2=1 := by
        by_contra hn
        have h0 : r%2=0 := by omega
        simp [h0] at hmod
        split at hmod <;> norm_num at hmod
      have hto : t%2=1 := by
        by_contra hn
        have h0 : t%2=0 := by omega
        simp [show r%2≠0 by omega,h0] at hmod
      exact ⟨r,t,hr,ht,hrt,hrtc,Or.inr ⟨hAeq,hBeq,hro,hto⟩⟩
    · have heven : (3888*r^8)%2=0 := by omega
      rw [h.1,heven] at hAodd
      contradiction

#print axioms q4_second_allocations


/-- Reduction of the exact oriented difference to a bounded modular test. -/
private theorem oriented_mod {a b r t v m : ℕ}
    (he : b*t^8=a*r^8+v^4) :
    (b*(t%m)^8)%m=((a*(r%m)^8)%m+((v%m)^4)%m)%m := by
  have hp (c x : ℕ) : (c*(x%m)^8)%m=(c*x^8)%m := by
    rw [Nat.mul_mod c ((x%m)^8),←Nat.pow_mod,←Nat.mul_mod]
  rw [hp,hp,←Nat.pow_mod,←Nat.add_mod,he]

/-- Both allocations force the same prime 41 into the first eighth-power factor.
This is a finite exhaustive congruence proof, not a search for solutions. -/
theorem second_alloc_forces_41 {r t v : ℕ}
    (he : t^8=972*r^8+v^4 ∨ 4*t^8=243*r^8+v^4) : 41∣r := by
  let residues : List ℕ := [0,1,4,10,16,18,23,25,31,37,40]
  have hv : ((v%41)^4)%41 ∈ residues := by
    have h : ∀ x : Fin 41, x.val^4%41 ∈ residues := by decide
    exact h ⟨v%41,Nat.mod_lt _ (by decide)⟩
  have test1 : ∀ x y : Fin 41,
      ((y.val^8%41+41-(972*x.val^8)%41)%41) ∈ residues →
      x.val=0 := by decide
  have test2 : ∀ x y : Fin 41,
      ((((4*y.val^8)%41)+41-(243*x.val^8)%41)%41) ∈ residues →
      x.val=0 := by decide
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rcases he with h|h
  · have h' := oriented_mod (a:=972) (b:=1) (m:=41) (by simpa using h)
    rw [one_mul] at h'
    apply test1 ⟨r%41,Nat.mod_lt _ (by decide)⟩ ⟨t%41,Nat.mod_lt _ (by decide)⟩
    change (((t%41)^8%41+41-(972*(r%41)^8)%41)%41) ∈ residues
    have hh : (((t%41)^8%41+41-(972*(r%41)^8)%41)%41)=((v%41)^4)%41 := by omega
    rwa [hh]
  · have h' := oriented_mod (a:=243) (b:=4) (m:=41) h
    apply test2 ⟨r%41,Nat.mod_lt _ (by decide)⟩ ⟨t%41,Nat.mod_lt _ (by decide)⟩
    change ((((4*(t%41)^8)%41)+41-(243*(r%41)^8)%41)%41) ∈ residues
    have hh : ((((4*(t%41)^8)%41)+41-(243*(r%41)^8)%41)%41)=((v%41)^4)%41 := by omega
    rwa [hh]

theorem second_alloc_first_forces_5 {r t v : ℕ}
    (he : t^8=972*r^8+v^4) : 5∣r := by
  have test : ∀ x y z : Fin 5,
    y.val^8%5=((972*x.val^8)%5+z.val^4%5)%5 → x.val=0 := by decide
  have h := oriented_mod (a:=972) (b:=1) (m:=5) (by simpa using he)
  rw [one_mul] at h
  exact Nat.dvd_iff_mod_eq_zero.mpr
    (test ⟨r%5,Nat.mod_lt _ (by decide)⟩ ⟨t%5,Nat.mod_lt _ (by decide)⟩
      ⟨v%5,Nat.mod_lt _ (by decide)⟩ h)

#print axioms second_alloc_forces_41
#print axioms second_alloc_first_forces_5


/-- Every genuine normalized witness has a forced prime coefficient
and a certified lower bound on its safe arithmetic parameter s. -/
theorem q4_second_support_bound {v w s : ℕ}
    (hw : 0<w) (hc : (v^8).Coprime (3888*w^8))
    (hs : s%2=1) (he : v^8+3888*w^8=s^2) :
    41∣w ∧ 243*41^8≤s := by
  have hvodd : v%2=1 := by
    by_contra h
    have h2 : 2∣v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := Nat.dvd_gcd (dvd_pow h2 (by decide : 8≠0))
      (dvd_mul_of_dvd_left (by decide : 2∣3888) (w^8))
    rw [hc.gcd_eq_one] at h
    norm_num at h
  obtain ⟨A,B,hA,hB,hab,hsum,hdiff,hprod⟩ := q4_second_split hw hc hs he
  obtain ⟨r,t,hr,ht,hrt,hrtc,halloc⟩ :=
    q4_second_allocations hA hB hw hab hvodd hdiff hprod
  have hEq : t^8=972*r^8+v^4 ∨ 4*t^8=243*r^8+v^4 := by
    rcases halloc with h|h
    · left; simpa [h.1,h.2.1] using hdiff
    · right; simpa [h.1,h.2.1] using hdiff
  have h41 : 41∣r := second_alloc_forces_41 hEq
  have hge : 41≤r := Nat.le_of_dvd hr h41
  refine ⟨dvd_trans h41 (by rw [←hrt]; exact dvd_mul_right _ _),?_⟩
  have hlow : 243*41^8≤243*r^8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 8)
  have hAr : 243*r^8≤A := by
    rcases halloc with h|h
    · rw [h.1]; omega
    · rw [h.1]
  omega

/-- In the primitive even (4,3,3) signature, 41 must divide the fourth-power
base, and its size is bounded below by the exact integer 1458*41^9.
The universal exclusion of all surviving bases is not asserted. -/
theorem q4_cubic_even_forces_41_bound {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) :
    41∣a ∧ 1458*41^9≤a := by
  obtain ⟨u,s,f,g,hu,hs,hsc,hA,hC,hf,hg,_,hcop,hSum,hDiff,hProd⟩ :=
    q4_cubic_coprime_factor_split ha hb ha2 hab heq
  obtain ⟨v,w,hv,hw,hvw,hvwc,halloc⟩ :=
    q4_eighth_coefficients_same_side hf hg hu hcop hProd hsc hSum
  have hsodd : s%2=1 := by
    by_contra hn
    have hh := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣s)
      (by decide : 2∣6)
    rw [hsc.gcd_eq_one] at hh
    norm_num at hh
  have h : 41∣u ∧ 243*41^8≤s := by
    rcases halloc with ⟨hf',hg'⟩|⟨hf',hg'⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hbound⟩ := q4_second_support_bound hw hcop hsodd hSum
      exact ⟨dvd_trans hd (by rw [←hvw]; exact dvd_mul_left _ _),hbound⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hbound⟩ := q4_second_support_bound hv hcop.symm hsodd (by simpa [add_comm] using hSum)
      exact ⟨dvd_trans hd (by rw [←hvw]; exact dvd_mul_right _ _),hbound⟩
  have h41 : 41≤u := Nat.le_of_dvd hu h.1
  constructor
  · rw [hA]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h.1 6) s
  · calc
      1458*41^9=6*41*(243*41^8) := by decide
      _≤6*u*s := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h41) h.2
      _=a := hA.symm

/-- New sieve on the original arbitrary-exponent branch; no numeric tolerance. -/
def Q4CubicSecondRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      41∣a ∧ 1458*41^9≤a^u) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      41∣b ∧ 1458*41^9≤b^u)

theorem q4_cubic_signature_second {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    41∣a ∧ 1458*41^9≤a^u := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  obtain ⟨hd,hbound⟩ := q4_cubic_even_forces_41_bound (pow_pos ha _) (pow_pos hb _) hA2
    (Nat.Coprime.pow _ _ hab) hnew
  exact ⟨(by decide : Nat.Prime 41).dvd_of_dvd_pow hd,hbound⟩

theorem q4_cubic_second_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicSecondRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    exact q4_cubic_signature_second (c:=c) (u:=u) (v:=v) (w:=w) ha hb hu h2 hab (by rw [←hx,←hy,←hz]; exact heq)
  · rintro ⟨hy,hx,hz,h2⟩
    exact q4_cubic_signature_second (c:=c) (u:=u) (v:=v) (w:=w) hb ha hu h2 hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact heq)

def ExclusaoResidualDescidaQ4ExactSecond : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicSecondRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_eighth_iff_second :
    ExclusaoResidualDescidaQ4ExactEighth ↔ ExclusaoResidualDescidaQ4ExactSecond := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he _ hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he hEq
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he
      (q4_cubic_second_restriction_of_solution ha hb hab hEq) hEq

#print axioms q4_second_support_bound
#print axioms q4_cubic_even_forces_41_bound
#print axioms q4_cubic_signature_second
#print axioms q4_cubic_second_restriction_of_solution
#print axioms residual_eighth_iff_second


set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Third exact coprime split in the second oriented allocation. -/
theorem q4_third_split {r t v : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hv : v%2=1) (htodd : t%2=1)
    (hc : (243*r^8).Coprime (4*t^8))
    (he : 4*t^8=243*r^8+v^4) :
    ∃ R W : ℕ, 0<R ∧ 0<W ∧ R*W=r ∧ R.Coprime W ∧
      4*t^4=R^8+243*W^8 ∧ 243*W^8=R^8+2*v^2 := by
  have htv : t.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpv
    have hpB : p∣4*t^8 := dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 8≠0)) _
    have hpA := Nat.dvd_sub hpB (dvd_pow hpv (by decide : 4≠0))
    have he' : 4*t^8-v^4=243*r^8 := by omega
    rw [he'] at hpA
    have hh := Nat.dvd_gcd hpA hpB
    rw [hc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hvlt : v^2 < 2*t^4 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    have hpos : 0<243*r^8 := by positivity
    nlinarith [he, show (2*t^4)^2=4*t^8 by ring,
      show (v^2)^2=v^4 by ring]
  let L := 2*t^4-v^2
  let H := 2*t^4+v^2
  have hL : 0<L := by dsimp [L]; omega
  have hH : 0<H := by dsimp [H]; positivity
  have hLadd : L+v^2=2*t^4 := by dsimp [L]; omega
  have hHdiff : H=L+2*v^2 := by dsimp [H]; omega
  have hsum : L+H=4*t^4 := by dsimp [H]; omega
  have hprod : L*H=243*r^8 := by
    nlinarith [congrArg (fun n : ℕ => n*n) hLadd,
      congrArg (fun n : ℕ => L*n) hHdiff,he,
      show (2*t^4)^2=4*t^8 by ring,show (v^2)^2=v^4 by ring]
  have hv2 : v^2%2=1 := by rw [Nat.pow_mod,hv]
  have hLo : L%2=1 := by
    have h := congrArg (fun n : ℕ => n%2) hLadd
    rw [Nat.add_mod,hv2] at h
    omega
  have hHo : H%2=1 := by omega
  have hLH : L.Coprime H := by
    apply Nat.coprime_of_dvd
    intro p hp hpL hpH
    have hp2 : p≠2 := by
      intro hh
      rw [hh,Nat.dvd_iff_mod_eq_zero,hLo] at hpL
      contradiction
    have hpd2 : ¬p∣2 := by
      intro hd
      exact hp2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd |>.resolve_left hp.ne_one)
    have hpd4 : ¬p∣4 := by
      intro hd
      exact hpd2 (hp.dvd_of_dvd_pow (show p∣2^2 by simpa using hd))
    have hpS := dvd_add hpL hpH
    rw [hsum] at hpS
    have hpD := Nat.dvd_sub hpH hpL
    rw [show H-L=2*v^2 by omega] at hpD
    have hpt := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpS).resolve_left hpd4)
    have hpv := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpD).resolve_left hpd2)
    have hh := Nat.dvd_gcd hpt hpv
    rw [htv.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have h16H : (16:ℕ).Coprime H := by
    apply Nat.coprime_of_dvd
    intro p hp hp16 hpH
    have hp2 := hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hp16)
    have hEq : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2 |>.resolve_left hp.ne_one
    rw [hEq,Nat.dvd_iff_mod_eq_zero,hHo] at hpH
    contradiction
  have hc' := h16H.mul_left hLH
  have hp' : (16*L)*H=3888*r^8 := by nlinarith
  obtain ⟨R,W,d,e,hR,hW,hd,he',hRW,hcop,hde,hf,hg,hcoeff⟩ :=
    coprime_eighth_split (by positivity) hH hr hc' hp'
  have ho : (e*W^8)%2=1 := by rwa [←hg]
  rcases coefficient_allocations hd he' hde hcoeff with h|h|h|h
  · rw [h.2] at ho
    omega
  · have hLe : L=R^8 := by rw [h.1] at hf; omega
    have hHe : H=243*W^8 := by rw [hg,h.2]
    exact ⟨R,W,hR,hW,hRW,hcop,by rw [hLe,hHe] at hsum; exact hsum.symm,
      by rwa [hLe,hHe] at hHdiff⟩
  · rw [h.2] at ho
    omega
  · have hLe : L=243*R^8 := by rw [h.1] at hf; omega
    rw [hLe] at hLadd
    have ht4 : t^4%16=1 := by
      rw [Nat.pow_mod]
      have h : ∀ x : Fin 16, x.val%2=1 → x.val^4%16=1 := by decide
      exact h ⟨t%16,Nat.mod_lt _ (by decide)⟩ (by change t%16%2=1; omega)
    have hv2' : v^2%16=1 ∨ v^2%16=9 := by
      rw [Nat.pow_mod]
      have h : ∀ x : Fin 16, x.val%2=1 → x.val^2%16=1 ∨ x.val^2%16=9 := by decide
      exact h ⟨v%16,Nat.mod_lt _ (by decide)⟩ (by change v%16%2=1; omega)
    have hR8 : R^8%16=0 ∨ R^8%16=1 := by
      rw [Nat.pow_mod]
      have h : ∀ x : Fin 16, x.val^8%16=0 ∨ x.val^8%16=1 := by decide
      exact h ⟨R%16,Nat.mod_lt _ (by decide)⟩
    have hm := congrArg (fun n : ℕ => n%16) hLadd
    rw [Nat.add_mod,Nat.mul_mod 243,Nat.mul_mod 2,ht4] at hm
    rcases hv2' with hh|hh <;> rcases hR8 with hr'|hr' <;> rw [hh,hr'] at hm <;> norm_num at hm
#print axioms q4_third_split

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-- Exact finite residue test at the prime 17; no search cutoff on integer bases. -/
theorem third_alloc_forces_17 {R W t v : ℕ}
    (hS : 4*t^4=R^8+243*W^8) (hD : 243*W^8=R^8+2*v^2) :
    17∣W := by
  let rs : List ℕ := [0, 1, 16]
  let ts : List ℕ := [0, 1, 4, 13, 16]
  let vs : List ℕ := [0, 1, 2, 4, 8, 9, 13, 15, 16]
  have hR : R^8%17 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^8%17 ∈ rs from by decide)
      ⟨R%17,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%17 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^8%17 ∈ rs from by decide)
      ⟨W%17,Nat.mod_lt _ (by decide)⟩
  have hT : (4*t^4)%17 ∈ ts := by
    have hh := (show ∀ x : Fin 17, (4*x.val^4)%17 ∈ ts from by decide)
      ⟨t%17,Nat.mod_lt _ (by decide)⟩
    change (4*(t%17)^4)%17 ∈ ts at hh
    rwa [Nat.mul_mod 4,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hV : (2*v^2)%17 ∈ vs := by
    have hh := (show ∀ x : Fin 17, (2*x.val^2)%17 ∈ vs from by decide)
      ⟨v%17,Nat.mod_lt _ (by decide)⟩
    change (2*(v%17)^2)%17 ∈ vs at hh
    rwa [Nat.mul_mod 2,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hs : (R^8%17+(243*(W^8%17))%17)%17 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%17) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (W^8) 17] at hd'
  have hd : (((243*(W^8%17))%17)+17-R^8%17)%17=(2*v^2)%17 := by omega
  have hdmem : (((243*(W^8%17))%17)+17-R^8%17)%17 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      (rs.get i+(243*rs.get j)%17)%17 ∈ ts →
      (((243*rs.get j)%17)+17-rs.get i)%17 ∈ vs →
      rs.get j=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hj] at hz
  exact (by decide : Nat.Prime 17).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms third_alloc_forces_17

/-- Exact finite residue test at the prime 41; no search cutoff on integer bases. -/
theorem third_alloc_forces_41 {R W t v : ℕ}
    (hS : 4*t^4=R^8+243*W^8) (hD : 243*W^8=R^8+2*v^2) :
    41∣W := by
  let rs : List ℕ := [0, 1, 10, 16, 18, 37]
  let ts : List ℕ := [0, 1, 4, 10, 16, 18, 23, 25, 31, 37, 40]
  let vs : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40]
  have hR : R^8%41 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^8%41 ∈ rs from by decide)
      ⟨R%41,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%41 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^8%41 ∈ rs from by decide)
      ⟨W%41,Nat.mod_lt _ (by decide)⟩
  have hT : (4*t^4)%41 ∈ ts := by
    have hh := (show ∀ x : Fin 41, (4*x.val^4)%41 ∈ ts from by decide)
      ⟨t%41,Nat.mod_lt _ (by decide)⟩
    change (4*(t%41)^4)%41 ∈ ts at hh
    rwa [Nat.mul_mod 4,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hV : (2*v^2)%41 ∈ vs := by
    have hh := (show ∀ x : Fin 41, (2*x.val^2)%41 ∈ vs from by decide)
      ⟨v%41,Nat.mod_lt _ (by decide)⟩
    change (2*(v%41)^2)%41 ∈ vs at hh
    rwa [Nat.mul_mod 2,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hs : (R^8%41+(243*(W^8%41))%41)%41 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%41) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (W^8) 41] at hd'
  have hd : (((243*(W^8%41))%41)+41-R^8%41)%41=(2*v^2)%41 := by omega
  have hdmem : (((243*(W^8%41))%41)+41-R^8%41)%41 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      (rs.get i+(243*rs.get j)%41)%41 ∈ ts →
      (((243*rs.get j)%41)+41-rs.get i)%41 ∈ vs →
      rs.get j=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hj] at hz
  exact (by decide : Nat.Prime 41).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms third_alloc_forces_41

/-- Exact finite residue test at the prime 137; no search cutoff on integer bases. -/
theorem third_alloc_forces_137 {R W t v : ℕ}
    (hS : 4*t^4=R^8+243*W^8) (hD : 243*W^8=R^8+2*v^2) :
    137∣W := by
  let rs : List ℕ := [0, 1, 16, 34, 38, 50, 56, 59, 60, 72, 73, 74, 88, 115, 119, 122, 123, 133]
  let ts : List ℕ := [0, 1, 4, 14, 15, 16, 18, 22, 34, 38, 49, 50, 56, 59, 60, 63, 64, 65, 72, 73, 74, 77, 78, 81, 87, 88, 99, 103, 115, 119, 121, 122, 123, 133, 136]
  let vs : List ℕ := [0, 1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 22, 25, 28, 30, 32, 34, 36, 37, 38, 39, 44, 49, 50, 56, 59, 60, 61, 63, 64, 65, 68, 69, 72, 73, 74, 76, 77, 78, 81, 87, 88, 93, 98, 99, 100, 101, 103, 105, 107, 109, 112, 115, 118, 119, 120, 121, 122, 123, 126, 128, 129, 130, 133, 135, 136]
  have hR : R^8%137 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^8%137 ∈ rs from by decide)
      ⟨R%137,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%137 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^8%137 ∈ rs from by decide)
      ⟨W%137,Nat.mod_lt _ (by decide)⟩
  have hT : (4*t^4)%137 ∈ ts := by
    have hh := (show ∀ x : Fin 137, (4*x.val^4)%137 ∈ ts from by decide)
      ⟨t%137,Nat.mod_lt _ (by decide)⟩
    change (4*(t%137)^4)%137 ∈ ts at hh
    rwa [Nat.mul_mod 4,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hV : (2*v^2)%137 ∈ vs := by
    have hh := (show ∀ x : Fin 137, (2*x.val^2)%137 ∈ vs from by decide)
      ⟨v%137,Nat.mod_lt _ (by decide)⟩
    change (2*(v%137)^2)%137 ∈ vs at hh
    rwa [Nat.mul_mod 2,←Nat.pow_mod,←Nat.mul_mod] at hh
  have hs : (R^8%137+(243*(W^8%137))%137)%137 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%137) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (W^8) 137] at hd'
  have hd : (((243*(W^8%137))%137)+137-R^8%137)%137=(2*v^2)%137 := by omega
  have hdmem : (((243*(W^8%137))%137)+137-R^8%137)%137 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      (rs.get i+(243*rs.get j)%137)%137 ∈ ts →
      (((243*rs.get j)%137)+137-rs.get i)%137 ∈ vs →
      rs.get j=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hj] at hz
  exact (by decide : Nat.Prime 137).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms third_alloc_forces_137


set_option maxHeartbeats 4000000

theorem third_alloc_combined {R W t v : ℕ}
    (hS : 4*t^4=R^8+243*W^8) (hD : 243*W^8=R^8+2*v^2) :
    95489∣W := by
  have h17 := third_alloc_forces_17 hS hD
  have h41 := third_alloc_forces_41 hS hD
  have h137 := third_alloc_forces_137 hS hD
  have h : 697∣W := (by decide : Nat.Coprime 17 41).mul_dvd_of_dvd_of_dvd h17 h41
  exact (by decide : Nat.Coprime 697 137).mul_dvd_of_dvd_of_dvd h h137

/-- A common exact lower bound surviving both coefficient allocations.
The first requires 410|r; the second requires 95489|r. -/
theorem q4_third_support_bound {v w s : ℕ}
    (hw : 0<w) (hc : (v^8).Coprime (3888*w^8))
    (hs : s%2=1) (he : v^8+3888*w^8=s^2) :
    41∣w ∧ (410∣w ∨ 95489∣w) ∧ 410≤w ∧ 972*410^8≤s := by
  have hvodd : v%2=1 := by
    by_contra h
    have h2 : 2∣v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := Nat.dvd_gcd (dvd_pow h2 (by decide : 8≠0))
      (dvd_mul_of_dvd_left (by decide : 2∣3888) (w^8))
    rw [hc.gcd_eq_one] at h
    norm_num at h
  obtain ⟨A,B,hA,hB,hab,hsum,hdiff,hprod⟩ := q4_second_split hw hc hs he
  obtain ⟨r,t,hr,ht,hrt,hrtc,halloc⟩ :=
    q4_second_allocations hA hB hw hab hvodd hdiff hprod
  have hEq : t^8=972*r^8+v^4 ∨ 4*t^8=243*r^8+v^4 := by
    rcases halloc with h|h
    · left; simpa [h.1,h.2.1] using hdiff
    · right; simpa [h.1,h.2.1] using hdiff
  have h41 : 41∣r := second_alloc_forces_41 hEq
  have hrw : r∣w := by rw [←hrt]; exact dvd_mul_right _ _
  refine ⟨dvd_trans h41 hrw,?_⟩
  have hA' : (410∣r ∨ 95489∣r) ∧ 410≤r ∧ 972*410^8≤A := by
    rcases halloc with h|h
    · have hEq : t^8=972*r^8+v^4 := by simpa [h.1,h.2.1] using hdiff
      have h5 := second_alloc_first_forces_5 hEq
      have h2 : 2∣r := Nat.dvd_iff_mod_eq_zero.mpr h.2.2.1
      have h10 : 10∣r := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
      have h410 : 410∣r := (by decide : Nat.Coprime 10 41).mul_dvd_of_dvd_of_dvd h10 h41
      have hge := Nat.le_of_dvd hr h410
      exact ⟨Or.inl h410,hge,by rw [h.1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 8)⟩
    · have hEq : 4*t^8=243*r^8+v^4 := by simpa [h.1,h.2.1] using hdiff
      have hcop : (243*r^8).Coprime (4*t^8) := by simpa [h.1,h.2.1] using hab
      obtain ⟨R,W,hR,hW,hRW,_,hS,hD⟩ := q4_third_split hr ht hvodd h.2.2.2 hcop hEq
      have hdiv := third_alloc_combined hS hD
      have hdivr : 95489∣r := dvd_trans hdiv (by rw [←hRW]; exact dvd_mul_left _ _)
      have hge := Nat.le_of_dvd hr hdivr
      have hge' : 820≤r := le_trans (by decide : 820≤95489) hge
      refine ⟨Or.inr hdivr,le_trans (by decide : 410≤820) hge',?_⟩
      rw [h.1]
      calc
        972*410^8 = 243*(4*410^8) := by ring
        _ ≤ 243*(2^8*410^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 4≤2^8))
        _ = 243*820^8 := by rw [show 820=2*410 by decide, mul_pow]
        _ ≤ 243*r^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge' 8)
  exact ⟨hA'.1.imp (fun h => dvd_trans h hrw) (fun h => dvd_trans h hrw),
    le_trans hA'.2.1 (Nat.le_of_dvd hw hrw), le_trans hA'.2.2 (by rw [←hsum]; exact Nat.le_add_right _ _)⟩

theorem q4_cubic_even_third_bound {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) :
    41∣a ∧ (410∣a ∨ 95489∣a) ∧ 5832*410^9≤a := by
  obtain ⟨u,s,f,g,hu,hs,hsc,hA,hC,hf,hg,_,hcop,hSum,hDiff,hProd⟩ :=
    q4_cubic_coprime_factor_split ha hb ha2 hab heq
  obtain ⟨v,w,hv,hw,hvw,hvwc,halloc⟩ :=
    q4_eighth_coefficients_same_side hf hg hu hcop hProd hsc hSum
  have hsodd : s%2=1 := by
    by_contra hn
    have hh := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣s)
      (by decide : 2∣6)
    rw [hsc.gcd_eq_one] at hh
    norm_num at hh
  have h : 41∣u ∧ (410∣u ∨ 95489∣u) ∧ 410≤u ∧ 972*410^8≤s := by
    rcases halloc with ⟨hf',hg'⟩|⟨hf',hg'⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hdisj,hbound,hsb⟩ := q4_third_support_bound hw hcop hsodd hSum
      have hd' : w∣u := by rw [←hvw]; exact dvd_mul_left _ _
      exact ⟨dvd_trans hd hd',hdisj.imp (fun h => dvd_trans h hd') (fun h => dvd_trans h hd'),le_trans hbound (Nat.le_of_dvd hu hd'),hsb⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hdisj,hbound,hsb⟩ := q4_third_support_bound hv hcop.symm hsodd (by simpa [add_comm] using hSum)
      have hd' : v∣u := by rw [←hvw]; exact dvd_mul_right _ _
      exact ⟨dvd_trans hd hd',hdisj.imp (fun h => dvd_trans h hd') (fun h => dvd_trans h hd'),le_trans hbound (Nat.le_of_dvd hu hd'),hsb⟩
  constructor
  · rw [hA]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h.1 6) s
  · have hua : u∣a := by rw [hA]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine ⟨h.2.1.imp (fun h => dvd_trans h hua) (fun h => dvd_trans h hua),?_⟩
    calc
      5832*410^9=6*410*(972*410^8) := by ring
      _≤6*u*s := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h.2.2.1) h.2.2.2
      _=a := hA.symm

def Q4CubicThirdRestriction (a b _c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      41∣a ∧ (410∣a ∨ 95489∣a) ∧ 5832*410^9≤a^u) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      41∣b ∧ (410∣b ∨ 95489∣b) ∧ 5832*410^9≤b^u)

theorem q4_cubic_signature_third {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    41∣a ∧ (410∣a ∨ 95489∣a) ∧ 5832*410^9≤a^u := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  obtain ⟨hd,hdisj,hbound⟩ := q4_cubic_even_third_bound (pow_pos ha _) (pow_pos hb _) hA2
    (Nat.Coprime.pow _ _ hab) hnew
  refine ⟨(by decide : Nat.Prime 41).dvd_of_dvd_pow hd,?_,hbound⟩
  rcases hdisj with h|h
  · left
    have h2 := (by decide : Nat.Prime 2).dvd_of_dvd_pow (dvd_trans (by decide : 2∣410) h)
    have h5 := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5∣410) h)
    have h41 := (by decide : Nat.Prime 41).dvd_of_dvd_pow (dvd_trans (by decide : 41∣410) h)
    have h10 : 10∣a := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
    exact (by decide : Nat.Coprime 10 41).mul_dvd_of_dvd_of_dvd h10 h41
  · right
    have h17 := (by decide : Nat.Prime 17).dvd_of_dvd_pow (dvd_trans (by decide : 17∣95489) h)
    have h41 := (by decide : Nat.Prime 41).dvd_of_dvd_pow (dvd_trans (by decide : 41∣95489) h)
    have h137 := (by decide : Nat.Prime 137).dvd_of_dvd_pow (dvd_trans (by decide : 137∣95489) h)
    have h697 : 697∣a := (by decide : Nat.Coprime 17 41).mul_dvd_of_dvd_of_dvd h17 h41
    exact (by decide : Nat.Coprime 697 137).mul_dvd_of_dvd_of_dvd h697 h137

theorem q4_cubic_third_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicThirdRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    exact q4_cubic_signature_third (c:=c) (u:=u) (v:=v) (w:=w) ha hb hu h2 hab (by rw [←hx,←hy,←hz]; exact heq)
  · rintro ⟨hy,hx,hz,h2⟩
    exact q4_cubic_signature_third (c:=c) (u:=u) (v:=v) (w:=w) hb ha hu h2 hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact heq)

def ExclusaoResidualDescidaQ4ExactThird : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicThirdRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_second_iff_third :
    ExclusaoResidualDescidaQ4ExactSecond ↔ ExclusaoResidualDescidaQ4ExactThird := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he _ hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he
      (q4_cubic_second_restriction_of_solution ha hb hab hEq) hEq
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he _ hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he
      (q4_cubic_third_restriction_of_solution ha hb hab hEq) hEq

#print axioms third_alloc_combined
#print axioms q4_third_support_bound
#print axioms q4_cubic_even_third_bound
#print axioms Q4CubicThirdRestriction
#print axioms q4_cubic_signature_third
#print axioms q4_cubic_third_restriction_of_solution
#print axioms ExclusaoResidualDescidaQ4ExactThird
#print axioms residual_second_iff_third



set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The first second-split branch also has a third, uniquely oriented
coprime factorization; the factor two is retained, not truncated. -/
theorem q4_first_orientation_third_split {r t v : ℕ}
    (hr : 0<r) (hv : v%2=1) (htodd : t%2=1)
    (hc : (972*r^8).Coprime (t^8))
    (he : t^8=972*r^8+v^4) :
    ∃ R W : ℕ, 0<R ∧ 0<W ∧ R*W=r ∧ R.Coprime W ∧
      R%2=0 ∧ W%2=1 ∧ t^4=243*R^8+W^8 ∧ W^8=243*R^8+v^2 := by
  have htv : t.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpv
    have hpB := dvd_pow hpt (by decide : 8≠0)
    have hpA := Nat.dvd_sub hpB (dvd_pow hpv (by decide : 4≠0))
    rw [show t^8-v^4=972*r^8 by omega] at hpA
    have hh := Nat.dvd_gcd hpA hpB
    rw [hc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hvlt : v^2<t^4 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    have hpos : 0<972*r^8 := by positivity
    nlinarith [he,show (t^4)^2=t^8 by ring,show (v^2)^2=v^4 by ring]
  have ht4 : t^4%2=1 := by rw [Nat.pow_mod,htodd]
  have hv2 : v^2%2=1 := by rw [Nat.pow_mod,hv]
  let L := (t^4-v^2)/2
  let H := L+v^2
  have hL : 0<L := by dsimp [L]; omega
  have hH : 0<H := by dsimp [H]; omega
  have hsum : L+H=t^4 := by dsimp [L,H]; omega
  have hdiff : H=L+v^2 := rfl
  have hprod : L*H=243*r^8 := by
    nlinarith [congrArg (fun n : ℕ => n*n) hsum,
      congrArg (fun n : ℕ => n*n) hdiff,he,
      show (t^4)^2=t^8 by ring,show (v^2)^2=v^4 by ring]
  have hLH : L.Coprime H := by
    apply Nat.coprime_of_dvd
    intro p hp hpL hpH
    have hpS := dvd_add hpL hpH
    rw [hsum] at hpS
    have hpD := Nat.dvd_sub hpH hpL
    rw [show H-L=v^2 by omega] at hpD
    have hpt := hp.dvd_of_dvd_pow hpS
    have hpv := hp.dvd_of_dvd_pow hpD
    have hh := Nat.dvd_gcd hpt hpv
    rw [htv.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hc16 (n : ℕ) (ho : n%2=1) : (16:ℕ).Coprime n := by
    apply Nat.coprime_of_dvd
    intro p hp hp16 hpn
    have hp2 := hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hp16)
    have hEq : p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2 |>.resolve_left hp.ne_one
    rw [hEq,Nat.dvd_iff_mod_eq_zero,ho] at hpn
    contradiction
  have alloc : ∃ R W : ℕ, 0<R ∧ 0<W ∧ R*W=r ∧ R.Coprime W ∧
      ((L=R^8 ∧ H=243*W^8) ∨ (L=243*R^8 ∧ H=W^8)) := by
    by_cases hHo : H%2=1
    · have hc' := (hc16 H hHo).mul_left hLH
      obtain ⟨R,W,d,e,hR,hW,hd,he',hRW,hcop,hde,hf,hg,hcoeff⟩ :=
        coprime_eighth_split (by positivity : 0<16*L) hH hr hc' (by nlinarith)
      have ho : (e*W^8)%2=1 := by rwa [←hg]
      rcases coefficient_allocations hd he' hde hcoeff with h|h|h|h
      · rw [h.2] at ho; omega
      · exact ⟨R,W,hR,hW,hRW,hcop,Or.inl ⟨by rw [h.1] at hf; omega,by rw [hg,h.2]⟩⟩
      · rw [h.2] at ho; omega
      · exact ⟨R,W,hR,hW,hRW,hcop,Or.inr ⟨by rw [h.1] at hf; omega,by rw [hg,h.2,one_mul]⟩⟩
    · have hLo : L%2=1 := by omega
      have hc' := (hc16 L hLo).symm.mul_right hLH
      obtain ⟨R,W,d,e,hR,hW,hd,he',hRW,hcop,hde,hf,hg,hcoeff⟩ :=
        coprime_eighth_split hL (by positivity : 0<16*H) hr hc' (by nlinarith)
      have ho : (d*R^8)%2=1 := by rwa [←hf]
      rcases coefficient_allocations hd he' hde hcoeff with h|h|h|h
      · exact ⟨R,W,hR,hW,hRW,hcop,Or.inl ⟨by rw [hf,h.1,one_mul],by rw [h.2] at hg; omega⟩⟩
      · rw [h.1] at ho; omega
      · exact ⟨R,W,hR,hW,hRW,hcop,Or.inr ⟨by rw [hf,h.1],by rw [h.2] at hg; omega⟩⟩
      · rw [h.1] at ho; omega
  obtain ⟨R,W,hR,hW,hRW,hcop,halloc⟩ := alloc
  have ht4' : t^4%16=1 := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 16, x.val%2=1 → x.val^4%16=1 from by decide)
      ⟨t%16,Nat.mod_lt _ (by decide)⟩ (by change t%16%2=1; omega)
  have hv2' : v^2%16=1 ∨ v^2%16=9 := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 16, x.val%2=1 → x.val^2%16=1 ∨ x.val^2%16=9 from by decide)
      ⟨v%16,Nat.mod_lt _ (by decide)⟩ (by change v%16%2=1; omega)
  have eighth (x : ℕ) : x^8%16=if x%2=0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have h : ∀ x : Fin 16, x.val^8%16=if x.val%2=0 then 0 else 1 := by decide
    simpa only [Nat.mod_mod_of_dvd x (by decide : 2∣16)] using
      h ⟨x%16,Nat.mod_lt _ (by decide)⟩
  rcases halloc with h|h
  · rw [h.1,h.2] at hsum hdiff
    have hS := congrArg (fun n : ℕ => n%16) hsum
    have hD := congrArg (fun n : ℕ => n%16) hdiff
    rw [Nat.add_mod,Nat.mul_mod 243,eighth R,eighth W,ht4'] at hS
    rw [Nat.mul_mod 243,Nat.add_mod,eighth R,eighth W] at hD
    split at hS <;> split at hS <;> norm_num at hS
    all_goals
      simp_all only [ite_eq_left]
      rcases hv2' with hv2'|hv2' <;> rw [hv2'] at hD <;> norm_num at hD
  · rw [h.1,h.2] at hsum hdiff
    have hS := congrArg (fun n : ℕ => n%16) hsum
    rw [Nat.add_mod,Nat.mul_mod 243,eighth R,eighth W,ht4'] at hS
    have hRo : R%2=0 := by by_contra hn; simp [hn] at hS; split at hS <;> norm_num at hS
    have hWo : W%2=1 := by
      by_contra hn
      have h0 : W%2=0 := by omega
      norm_num [hRo,h0] at hS
    exact ⟨R,W,hR,hW,hRW,hcop,hRo,hWo,hsum.symm,hdiff⟩
#print axioms q4_first_orientation_third_split

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem first_third_alloc_forces_5 {R W t v : ℕ}
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    5∣R := by
  let rs : List ℕ := [0, 1]
  let ts : List ℕ := [0, 1]
  let vs : List ℕ := [0, 1, 4]
  have hR : R^8%5 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 5, x.val^8%5 ∈ rs from by decide)
      ⟨R%5,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%5 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 5, x.val^8%5 ∈ rs from by decide)
      ⟨W%5,Nat.mod_lt _ (by decide)⟩
  have hT : t^4%5 ∈ ts := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 5, x.val^4%5 ∈ ts from by decide)
      ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have hV : v^2%5 ∈ vs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 5, x.val^2%5 ∈ vs from by decide)
      ⟨v%5,Nat.mod_lt _ (by decide)⟩
  have hs : ((243*(R^8%5))%5+W^8%5)%5 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%5) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (R^8) 5] at hd'
  have hd : (W^8%5+5-(243*(R^8%5))%5)%5=v^2%5 := by omega
  have hdmem : (W^8%5+5-(243*(R^8%5))%5)%5 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      ((243*rs.get i)%5+rs.get j)%5 ∈ ts →
      (rs.get j+5-(243*rs.get i)%5)%5 ∈ vs →
      rs.get i=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hi] at hz
  exact (by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms first_third_alloc_forces_5

theorem first_third_alloc_forces_17 {R W t v : ℕ}
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    17∣R := by
  let rs : List ℕ := [0, 1, 16]
  let ts : List ℕ := [0, 1, 4, 13, 16]
  let vs : List ℕ := [0, 1, 2, 4, 8, 9, 13, 15, 16]
  have hR : R^8%17 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^8%17 ∈ rs from by decide)
      ⟨R%17,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%17 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^8%17 ∈ rs from by decide)
      ⟨W%17,Nat.mod_lt _ (by decide)⟩
  have hT : t^4%17 ∈ ts := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^4%17 ∈ ts from by decide)
      ⟨t%17,Nat.mod_lt _ (by decide)⟩
  have hV : v^2%17 ∈ vs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 17, x.val^2%17 ∈ vs from by decide)
      ⟨v%17,Nat.mod_lt _ (by decide)⟩
  have hs : ((243*(R^8%17))%17+W^8%17)%17 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%17) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (R^8) 17] at hd'
  have hd : (W^8%17+17-(243*(R^8%17))%17)%17=v^2%17 := by omega
  have hdmem : (W^8%17+17-(243*(R^8%17))%17)%17 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      ((243*rs.get i)%17+rs.get j)%17 ∈ ts →
      (rs.get j+17-(243*rs.get i)%17)%17 ∈ vs →
      rs.get i=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hi] at hz
  exact (by decide : Nat.Prime 17).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms first_third_alloc_forces_17

theorem first_third_alloc_forces_29 {R W t v : ℕ}
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    29∣R := by
  let rs : List ℕ := [0, 1, 7, 16, 20, 23, 24, 25]
  let ts : List ℕ := [0, 1, 7, 16, 20, 23, 24, 25]
  let vs : List ℕ := [0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]
  have hR : R^8%29 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 29, x.val^8%29 ∈ rs from by decide)
      ⟨R%29,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%29 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 29, x.val^8%29 ∈ rs from by decide)
      ⟨W%29,Nat.mod_lt _ (by decide)⟩
  have hT : t^4%29 ∈ ts := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 29, x.val^4%29 ∈ ts from by decide)
      ⟨t%29,Nat.mod_lt _ (by decide)⟩
  have hV : v^2%29 ∈ vs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 29, x.val^2%29 ∈ vs from by decide)
      ⟨v%29,Nat.mod_lt _ (by decide)⟩
  have hs : ((243*(R^8%29))%29+W^8%29)%29 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%29) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (R^8) 29] at hd'
  have hd : (W^8%29+29-(243*(R^8%29))%29)%29=v^2%29 := by omega
  have hdmem : (W^8%29+29-(243*(R^8%29))%29)%29 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      ((243*rs.get i)%29+rs.get j)%29 ∈ ts →
      (rs.get j+29-(243*rs.get i)%29)%29 ∈ vs →
      rs.get i=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hi] at hz
  exact (by decide : Nat.Prime 29).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms first_third_alloc_forces_29

theorem first_third_alloc_forces_41 {R W t v : ℕ}
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    41∣R := by
  let rs : List ℕ := [0, 1, 10, 16, 18, 37]
  let ts : List ℕ := [0, 1, 4, 10, 16, 18, 23, 25, 31, 37, 40]
  let vs : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40]
  have hR : R^8%41 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^8%41 ∈ rs from by decide)
      ⟨R%41,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%41 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^8%41 ∈ rs from by decide)
      ⟨W%41,Nat.mod_lt _ (by decide)⟩
  have hT : t^4%41 ∈ ts := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^4%41 ∈ ts from by decide)
      ⟨t%41,Nat.mod_lt _ (by decide)⟩
  have hV : v^2%41 ∈ vs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 41, x.val^2%41 ∈ vs from by decide)
      ⟨v%41,Nat.mod_lt _ (by decide)⟩
  have hs : ((243*(R^8%41))%41+W^8%41)%41 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%41) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (R^8) 41] at hd'
  have hd : (W^8%41+41-(243*(R^8%41))%41)%41=v^2%41 := by omega
  have hdmem : (W^8%41+41-(243*(R^8%41))%41)%41 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      ((243*rs.get i)%41+rs.get j)%41 ∈ ts →
      (rs.get j+41-(243*rs.get i)%41)%41 ∈ vs →
      rs.get i=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hi] at hz
  exact (by decide : Nat.Prime 41).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms first_third_alloc_forces_41

theorem first_third_alloc_forces_137 {R W t v : ℕ}
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    137∣R := by
  let rs : List ℕ := [0, 1, 16, 34, 38, 50, 56, 59, 60, 72, 73, 74, 88, 115, 119, 122, 123, 133]
  let ts : List ℕ := [0, 1, 4, 14, 15, 16, 18, 22, 34, 38, 49, 50, 56, 59, 60, 63, 64, 65, 72, 73, 74, 77, 78, 81, 87, 88, 99, 103, 115, 119, 121, 122, 123, 133, 136]
  let vs : List ℕ := [0, 1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 22, 25, 28, 30, 32, 34, 36, 37, 38, 39, 44, 49, 50, 56, 59, 60, 61, 63, 64, 65, 68, 69, 72, 73, 74, 76, 77, 78, 81, 87, 88, 93, 98, 99, 100, 101, 103, 105, 107, 109, 112, 115, 118, 119, 120, 121, 122, 123, 126, 128, 129, 130, 133, 135, 136]
  have hR : R^8%137 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^8%137 ∈ rs from by decide)
      ⟨R%137,Nat.mod_lt _ (by decide)⟩
  have hW : W^8%137 ∈ rs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^8%137 ∈ rs from by decide)
      ⟨W%137,Nat.mod_lt _ (by decide)⟩
  have hT : t^4%137 ∈ ts := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^4%137 ∈ ts from by decide)
      ⟨t%137,Nat.mod_lt _ (by decide)⟩
  have hV : v^2%137 ∈ vs := by
    rw [Nat.pow_mod]
    exact (show ∀ x : Fin 137, x.val^2%137 ∈ vs from by decide)
      ⟨v%137,Nat.mod_lt _ (by decide)⟩
  have hs : ((243*(R^8%137))%137+W^8%137)%137 ∈ ts := by
    rw [Nat.mul_mod_mod,←Nat.add_mod,←hS]
    exact hT
  have hd' := congrArg (fun n : ℕ => n%137) hD
  rw [Nat.add_mod, ←Nat.mul_mod_mod 243 (R^8) 137] at hd'
  have hd : (W^8%137+137-(243*(R^8%137))%137)%137=v^2%137 := by omega
  have hdmem : (W^8%137+137-(243*(R^8%137))%137)%137 ∈ vs := by rwa [hd]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hR
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hW
  have test : ∀ i j : Fin rs.length,
      ((243*rs.get i)%137+rs.get j)%137 ∈ ts →
      (rs.get j+137-(243*rs.get i)%137)%137 ∈ vs →
      rs.get i=0 := by decide
  rw [←hi,←hj] at hs hdmem
  have hz := test i j hs hdmem
  rw [hi] at hz
  exact (by decide : Nat.Prime 137).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hz)
#print axioms first_third_alloc_forces_137


set_option maxHeartbeats 4000000

theorem first_third_alloc_combined {R W t v : ℕ} (hRo : R%2=0)
    (hS : t^4=243*R^8+W^8) (hD : W^8=243*R^8+v^2) :
    27691810∣R := by
  have h2 : 2∣R := Nat.dvd_iff_mod_eq_zero.mpr hRo
  have h5 := first_third_alloc_forces_5 hS hD
  have h17 := first_third_alloc_forces_17 hS hD
  have h29 := first_third_alloc_forces_29 hS hD
  have h41 := first_third_alloc_forces_41 hS hD
  have h137 := first_third_alloc_forces_137 hS hD
  have h10 : 10∣R := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  have h290 : 290∣R := (by decide : Nat.Coprime 10 29).mul_dvd_of_dvd_of_dvd h10 h29
  have h697 : 697∣R := (by decide : Nat.Coprime 17 41).mul_dvd_of_dvd_of_dvd h17 h41
  have h95489 : 95489∣R := (by decide : Nat.Coprime 697 137).mul_dvd_of_dvd_of_dvd h697 h137
  exact (by decide : Nat.Coprime 290 95489).mul_dvd_of_dvd_of_dvd h290 h95489

/-- Both exact coefficient allocations force the same three primes, and
first orientation imposes two more primes and parity. -/
theorem q4_both_orientations_support_bound {v w s : ℕ}
    (hw : 0<w) (hc : (v^8).Coprime (3888*w^8))
    (hs : s%2=1) (he : v^8+3888*w^8=s^2) :
    95489∣w ∧ 95489≤w ∧ 243*95489^8≤s := by
  have hvodd : v%2=1 := by
    by_contra h
    have h2 : 2∣v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := Nat.dvd_gcd (dvd_pow h2 (by decide : 8≠0))
      (dvd_mul_of_dvd_left (by decide : 2∣3888) (w^8))
    rw [hc.gcd_eq_one] at h
    norm_num at h
  obtain ⟨A,B,hA,hB,hab,hsum,hdiff,hprod⟩ := q4_second_split hw hc hs he
  obtain ⟨r,t,hr,ht,hrt,hrtc,halloc⟩ :=
    q4_second_allocations hA hB hw hab hvodd hdiff hprod
  have hrw : r∣w := by rw [←hrt]; exact dvd_mul_right _ _
  have h : 95489∣r ∧ 243*95489^8≤A := by
    rcases halloc with h|h
    · have hEq : t^8=972*r^8+v^4 := by simpa [h.1,h.2.1] using hdiff
      have hcop : (972*r^8).Coprime (t^8) := by simpa [h.1,h.2.1] using hab
      obtain ⟨R,W,hR,hW,hRW,_,hRo,_,hS,hD⟩ :=
        q4_first_orientation_third_split hr hvodd h.2.2.2 hcop hEq
      have hdiv := first_third_alloc_combined hRo hS hD
      have hdivr : 27691810∣r := dvd_trans hdiv (by rw [←hRW]; exact dvd_mul_right _ _)
      have hge := Nat.le_of_dvd hr hdivr
      have hge' : 95489≤r := le_trans (by decide : 95489≤27691810) hge
      refine ⟨dvd_trans (by decide : 95489∣27691810) hdivr,?_⟩
      rw [h.1]
      exact Nat.mul_le_mul (by decide : 243≤972) (Nat.pow_le_pow_left hge' 8)
    · have hEq : 4*t^8=243*r^8+v^4 := by simpa [h.1,h.2.1] using hdiff
      have hcop : (243*r^8).Coprime (4*t^8) := by simpa [h.1,h.2.1] using hab
      obtain ⟨R,W,hR,hW,hRW,_,hS,hD⟩ := q4_third_split hr ht hvodd h.2.2.2 hcop hEq
      have hdiv := third_alloc_combined hS hD
      have hdivr : 95489∣r := dvd_trans hdiv (by rw [←hRW]; exact dvd_mul_left _ _)
      have hge := Nat.le_of_dvd hr hdivr
      exact ⟨hdivr,by rw [h.1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 8)⟩
  have hdw := dvd_trans h.1 hrw
  exact ⟨hdw,Nat.le_of_dvd hw hdw,le_trans h.2 (by rw [←hsum]; exact Nat.le_add_right _ _)⟩

theorem q4_cubic_even_both_third_bound {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) :
    95489∣a ∧ 1458*95489^9≤a := by
  obtain ⟨u,s,f,g,hu,hs,hsc,hA,hC,hf,hg,_,hcop,hSum,hDiff,hProd⟩ :=
    q4_cubic_coprime_factor_split ha hb ha2 hab heq
  obtain ⟨v,w,hv,hw,hvw,hvwc,halloc⟩ :=
    q4_eighth_coefficients_same_side hf hg hu hcop hProd hsc hSum
  have hsodd : s%2=1 := by
    by_contra hn
    have hh := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣s)
      (by decide : 2∣6)
    rw [hsc.gcd_eq_one] at hh
    norm_num at hh
  have h : 95489∣u ∧ 95489≤u ∧ 243*95489^8≤s := by
    rcases halloc with ⟨hf',hg'⟩|⟨hf',hg'⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hbound,hsb⟩ := q4_both_orientations_support_bound hw hcop hsodd hSum
      have hd' : w∣u := by rw [←hvw]; exact dvd_mul_left _ _
      exact ⟨dvd_trans hd hd',le_trans hbound (Nat.le_of_dvd hu hd'),hsb⟩
    · rw [hf',hg'] at hcop hSum
      obtain ⟨hd,hbound,hsb⟩ := q4_both_orientations_support_bound hv hcop.symm hsodd (by simpa [add_comm] using hSum)
      have hd' : v∣u := by rw [←hvw]; exact dvd_mul_right _ _
      exact ⟨dvd_trans hd hd',le_trans hbound (Nat.le_of_dvd hu hd'),hsb⟩
  constructor
  · rw [hA]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h.1 6) s
  · calc
      1458*95489^9=6*95489*(243*95489^8) := by ring
      _≤6*u*s := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h.2.1) h.2.2
      _=a := hA.symm

def Q4CubicBothThirdRestriction (a b _c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      95489∣a ∧ 1458*95489^9≤a^u) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      95489∣b ∧ 1458*95489^9≤b^u)

theorem q4_cubic_signature_both_third {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    95489∣a ∧ 1458*95489^9≤a^u := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  obtain ⟨hd,hbound⟩ := q4_cubic_even_both_third_bound (pow_pos ha _) (pow_pos hb _) hA2
    (Nat.Coprime.pow _ _ hab) hnew
  have h17 := (by decide : Nat.Prime 17).dvd_of_dvd_pow (dvd_trans (by decide : 17∣95489) hd)
  have h41 := (by decide : Nat.Prime 41).dvd_of_dvd_pow (dvd_trans (by decide : 41∣95489) hd)
  have h137 := (by decide : Nat.Prime 137).dvd_of_dvd_pow (dvd_trans (by decide : 137∣95489) hd)
  have h697 : 697∣a := (by decide : Nat.Coprime 17 41).mul_dvd_of_dvd_of_dvd h17 h41
  exact ⟨(by decide : Nat.Coprime 697 137).mul_dvd_of_dvd_of_dvd h697 h137,hbound⟩

theorem q4_cubic_both_third_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicBothThirdRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    exact q4_cubic_signature_both_third (c:=c) (u:=u) (v:=v) (w:=w) ha hb hu h2 hab (by rw [←hx,←hy,←hz]; exact heq)
  · rintro ⟨hy,hx,hz,h2⟩
    exact q4_cubic_signature_both_third (c:=c) (u:=u) (v:=v) (w:=w) hb ha hu h2 hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact heq)

def ExclusaoResidualDescidaQ4ExactBothThird : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_third_iff_both_third :
    ExclusaoResidualDescidaQ4ExactThird ↔ ExclusaoResidualDescidaQ4ExactBothThird := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he _ hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he
      (q4_cubic_third_restriction_of_solution ha hb hab hEq) hEq
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he _ hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he
      (q4_cubic_both_third_restriction_of_solution ha hb hab hEq) hEq

#print axioms first_third_alloc_combined
#print axioms q4_both_orientations_support_bound
#print axioms q4_cubic_even_both_third_bound
#print axioms Q4CubicBothThirdRestriction
#print axioms q4_cubic_signature_both_third
#print axioms q4_cubic_both_third_restriction_of_solution
#print axioms ExclusaoResidualDescidaQ4ExactBothThird
#print axioms residual_third_iff_both_third


end ATK.BealFermatDescent
