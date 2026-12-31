import ATK.BealQ4SecondSplit
namespace ATK.BealFermatDescent
open ATK.BealReduction

theorem q4_cubic_three_free_exact {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h3 : ¬ 3 ∣ a)
    (hab : a.Coprime b) (he : a^4+b^3=c^3) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧
      c=b+r^4 ∧ c^2+c*b+b^2=s^4 ∧ a=r*s := by
  have hp : Nat.Prime 3 := by decide
  have hlt : b<c := by
    by_contra hn
    have h := Nat.pow_le_pow_left (show c≤b by omega) 3
    have hpos : 0<a^4 := by positivity
    omega
  set d := c-b with hd
  have hcd : c=b+d := by omega
  have hd0 : 0<d := by omega
  let q := geometricDifference b c 3
  have hq : q=c^2+c*b+b^2 := by
    dsimp [q]
    simp [geometricDifference]
    ring
  have hq0 : 0<q := by rw [hq]; positivity
  have hprod : d*q=a^4 := by
    have hf := geometricDifference_factor hcd 3
    change c^3=b^3+d*q at hf
    omega
  have hbc := coprime_bc_de_ab (by decide : 0<3) (by decide : 0<3) he hab
  have hbd : b.Coprime d := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpd
    have hpc : p∣c := by rw [hcd]; exact dvd_add hpb hpd
    have hh := Nat.dvd_gcd hpb hpc
    rw [hbc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hd3 : ¬3∣d := by
    intro h
    have hf : 3∣a^4 := by rw [←hprod]; exact dvd_mul_of_dvd_left h _
    exact h3 (hp.dvd_of_dvd_pow hf)
  have hcop : d.Coprime q := geometricDifference_coprime hcd hbd hp hd3
  obtain ⟨s,hs⟩ := coprime_fourth_factor hd0.ne' hq0.ne' hcop hprod
  obtain ⟨r,hr⟩ := coprime_fourth_factor hq0.ne' hd0.ne' hcop.symm (by rw [mul_comm]; exact hprod)
  have hr0 : 0<r := by
    by_contra h
    have hz : r=0 := by omega
    simp [hz] at hr
    omega
  have hs0 : 0<s := by
    by_contra h
    have hz : s=0 := by omega
    simp [hz] at hs
    omega
  have hpw : (r*s)^4=a^4 := by rw [mul_pow,←hr,←hs,hprod]
  have haeq : a=r*s := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
  exact ⟨r,s,hr0,hs0,hcd.trans (by rw [hr]),hq.symm.trans hs,haeq⟩

theorem fourth16_odd (n : ℕ) (hn : n%2=1) :
    (n : ZMod 16)^4=1 := by
  have hf : ∀ t : Fin 16, t.val%2=1 → (t.val : ZMod 16)^4=1 := by decide
  have hm : (n%16)%2=1 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 2∣16)]
    exact hn
  have h := hf ⟨n%16,Nat.mod_lt _ (by decide)⟩ hm
  have hcast : ((n%16 : ℕ) : ZMod 16) = (n : ZMod 16) := by simp
  change ((n%16 : ℕ) : ZMod 16)^4=1 at h
  simpa only [hcast] using h

theorem q4_cubic_three_free_odd_mod16 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (haodd : a%2=1) (h3 : ¬3∣a)
    (hab : a.Coprime b) (he : a^4+b^3=c^3) :
    b%16=0 ∧ c%16=1 ∨ b%16=15 ∧ c%16=0 := by
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_free_exact ha hb h3 hab he
  have hr : r%2=1 := by
    rw [hA,Nat.mul_mod] at haodd
    have hr := Nat.mod_lt r (by decide : 0<2)
    have hs := Nat.mod_lt s (by decide : 0<2)
    interval_cases (r%2) <;> interval_cases (s%2) <;> simp_all
  have hs : s%2=1 := by
    rw [hA,Nat.mul_mod] at haodd
    rw [hr,one_mul,Nat.mod_mod] at haodd
    exact haodd
  have hc' : (c : ZMod 16)=(b : ZMod 16)+1 := by
    rw [hc,Nat.cast_add,Nat.cast_pow,fourth16_odd r hr]
  have hq' : (c : ZMod 16)^2+(c : ZMod 16)*(b : ZMod 16)+(b : ZMod 16)^2=1 := by
    have hh : (c : ZMod 16)^2+(c : ZMod 16)*(b : ZMod 16)+(b : ZMod 16)^2=(s : ZMod 16)^4 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 16)) hq
    exact hh.trans (fourth16_odd s hs)
  have hf : ∀ B C : ZMod 16, C=B+1 → C^2+C*B+B^2=1 →
      (B=0 ∧ C=1) ∨ (B=15 ∧ C=0) := by decide
  rcases hf _ _ hc' hq' with h|h
  · refine Or.inl ⟨?_,?_⟩
    · have hh := congrArg ZMod.val h.1
      change b%16=0 at hh
      exact hh
    · have hh := congrArg ZMod.val h.2
      change c%16=1 at hh
      exact hh
  · refine Or.inr ⟨?_,?_⟩
    · have hh := congrArg ZMod.val h.1
      change b%16=15 at hh
      exact hh
    · have hh := congrArg ZMod.val h.2
      change c%16=0 at hh
      exact hh

#print axioms q4_cubic_three_free_exact
#print axioms fourth16_odd
#print axioms q4_cubic_three_free_odd_mod16

theorem q4_cubic_three_dvd_exact {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (h3a : 3∣a)
    (hab : a.Coprime b) (heq : a^4+b^3=c^3) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧
      c=b+27*r^4 ∧ c^2+c*b+b^2=3*s^4 ∧ a=3*r*s := by
  have hp : Nat.Prime 3 := by decide
  obtain ⟨A,hA⟩ := h3a
  have h3b : ¬ 3∣b := by
    intro h
    have hh := Nat.dvd_gcd (show 3∣a from ⟨A,hA⟩) h
    rw [hab.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hcmod : c%3=b%3 := by
    have h := congrArg (fun n : ℕ => n%3) heq
    rw [Nat.add_mod,Nat.pow_mod a 4,Nat.dvd_iff_mod_eq_zero.mp (show 3∣a from ⟨A,hA⟩),
      cube_mod_three b,cube_mod_three c] at h
    simpa using h.symm
  have hlt : b<c := by
    by_contra hn
    have h := Nat.pow_le_pow_left (show c≤b by omega) 3
    have hpos : 0<a^4 := by positivity
    omega
  set d := c-b with hd
  have hcd : c=b+d := by omega
  have hd3 : 3∣d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h := hcmod
    rw [hcd,Nat.add_mod] at h
    omega
  obtain ⟨k,hk⟩ := hd3
  have hck : c=b+3*k := by omega
  have hk0 : 0<k := by omega
  let q := b^2+3*b*k+3*k^2
  have hq0 : 0<q := by dsimp [q]; positivity
  have hq : c^2+c*b+b^2=3*q := by rw [hck]; dsimp [q]; ring
  have hgroup : k*q=9*A^4 := by
    have h := heq
    rw [hA,hck] at h
    dsimp [q]
    nlinarith
  have hq3 : ¬ 3∣q := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change (b^2+3*b*k+3*k^2)%3 ≠ 0
    have hb3 : b%3=1 ∨ b%3=2 := by
      rw [Nat.dvd_iff_mod_eq_zero] at h3b
      omega
    have h1 : (3*b*k)%3=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨b*k,by ring⟩
    have h2 : (3*k^2)%3=0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right 3 _)
    rw [Nat.add_mod (b^2+3*b*k) (3*k^2),h2,add_zero,Nat.mod_mod,
      Nat.add_mod (b^2) (3*b*k),h1,add_zero,Nat.mod_mod,Nat.pow_mod]
    rcases hb3 with h|h <;> simp [h]
  have hk9 : 9∣k := by
    have hk3 : 3∣k := by
      have h : 3∣k*q := by rw [hgroup]; exact ⟨3*A^4,by ring⟩
      exact (hp.dvd_mul.mp h).resolve_right hq3
    obtain ⟨j,hj⟩ := hk3
    have h : j*q=3*A^4 := by
      rw [hj] at hgroup
      nlinarith
    have hj3 : 3∣j := by
      have hh : 3∣j*q := by rw [h]; exact dvd_mul_right 3 _
      exact (hp.dvd_mul.mp hh).resolve_right hq3
    obtain ⟨l,hl⟩ := hj3
    exact ⟨l,by rw [hj,hl]; ring⟩
  obtain ⟨l,hl⟩ := hk9
  have hl0 : 0<l := by omega
  have hprod : l*q=A^4 := by
    rw [hl] at hgroup
    nlinarith
  have hbc := ATK.BealReduction.coprime_bc_de_ab (by decide : 0 < 3) (by decide : 0 < 3) heq hab
  have hlq : l.Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpq
    have hpk : p∣k := by rw [hl]; exact dvd_mul_of_dvd_right hpl _
    have hp3k : p∣3*k := dvd_mul_of_dvd_right hpk _
    have hpbsq : p∣b^2 := by
      have h1 : p∣3*b*k := dvd_mul_of_dvd_right hpk _
      have h2 : p∣3*k^2 := dvd_mul_of_dvd_right (dvd_pow hpk (by decide : 2≠0)) _
      have hh : p∣3*b*k+3*k^2 := dvd_add h1 h2
      have he : q=b^2+(3*b*k+3*k^2) := by dsimp [q]; ring
      rw [he] at hpq
      exact (Nat.dvd_add_iff_left hh).mpr hpq
    have hpb := hp.dvd_of_dvd_pow hpbsq
    have hpc : p∣c := by rw [hck]; exact dvd_add hpb hp3k
    have hh := Nat.dvd_gcd hpb hpc
    rw [hbc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  obtain ⟨s,hs⟩ := coprime_fourth_factor hl0.ne' hq0.ne' hlq hprod
  obtain ⟨r,hr⟩ := coprime_fourth_factor hq0.ne' hl0.ne' hlq.symm (by rw [mul_comm]; exact hprod)
  have hr0 : 0<r := by
    by_contra h
    have hz : r=0 := by omega
    simp [hz] at hr
    omega
  have hs0 : 0<s := by
    by_contra h
    have hz : s=0 := by omega
    simp [hz] at hs
    omega
  have hApow : (r*s)^4=A^4 := by rw [mul_pow,←hr,←hs,hprod]
  have hAe : A=r*s := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
  refine ⟨r,s,hr0,hs0,?_,?_,?_⟩
  · rw [hck,hl,hr]; ring
  · rw [hq,hs]
  · rw [hA,hAe]; ring

theorem q4_cubic_three_dvd_odd_mod16 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (haodd : a%2=1) (h3 : 3∣a)
    (hab : a.Coprime b) (he : a^4+b^3=c^3) :
    b%16=7 ∧ c%16=2 ∨ b%16=14 ∧ c%16=9 := by
  obtain ⟨r,s,_,_,hc,hq,hA⟩ := q4_cubic_three_dvd_exact ha hb h3 hab he
  have hr : r%2=1 := by
    rw [hA,Nat.mul_mod,Nat.mul_mod 3 r] at haodd
    have hr := Nat.mod_lt r (by decide : 0<2)
    have hs := Nat.mod_lt s (by decide : 0<2)
    interval_cases (r%2) <;> interval_cases (s%2) <;> simp_all
  have hs : s%2=1 := by
    have hp : (3*r)%2=1 := by rw [Nat.mul_mod,hr]
    rw [hA,Nat.mul_mod,hp,one_mul,Nat.mod_mod] at haodd
    exact haodd
  have hc' : (c : ZMod 16)=(b : ZMod 16)+27 := by
    rw [hc,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,fourth16_odd r hr,mul_one]
    norm_num
  have hq' : (c : ZMod 16)^2+(c : ZMod 16)*(b : ZMod 16)+(b : ZMod 16)^2=3 := by
    have hh : (c : ZMod 16)^2+(c : ZMod 16)*(b : ZMod 16)+(b : ZMod 16)^2=3*(s : ZMod 16)^4 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod 16)) hq
    rw [hh,fourth16_odd s hs,mul_one]
  have hf : ∀ B C : ZMod 16, C=B+27 → C^2+C*B+B^2=3 →
      (B=7 ∧ C=2) ∨ (B=14 ∧ C=9) := by decide
  rcases hf _ _ hc' hq' with h|h
  · refine Or.inl ⟨?_,?_⟩
    · have hh := congrArg ZMod.val h.1
      change b%16=7 at hh
      exact hh
    · have hh := congrArg ZMod.val h.2
      change c%16=2 at hh
      exact hh
  · refine Or.inr ⟨?_,?_⟩
    · have hh := congrArg ZMod.val h.1
      change b%16=14 at hh
      exact hh
    · have hh := congrArg ZMod.val h.2
      change c%16=9 at hh
      exact hh

theorem power_mod4_two_forces_one {b v : ℕ} (hv : 0<v)
    (h : b^v%4=2) : v=1 := by
  by_contra hn
  have hv2 : 2≤v := by omega
  have h2 : 2∣b^v := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [←Nat.mod_mod_of_dvd (b^v) (by decide : 2∣4),h]
  obtain ⟨k,hk⟩ := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2
  have hd : 4∣b^2 := ⟨k^2,by rw [hk,mul_pow]; ring⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv2
  have h4 : 4∣b^v := by rw [ht,pow_add]; exact dvd_mul_of_dvd_left hd _
  exact (by decide : (2:ℕ)≠0) (h.symm.trans (Nat.dvd_iff_mod_eq_zero.mp h4))

theorem q4_cubic_three_dvd_odd_exponents {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (haodd : a%2=1) (h3 : 3∣a)
    (hab : a.Coprime b) (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    v=1 ∨ w=1 := by
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  have hodd : (a^u)%2=1 := by rw [Nat.pow_mod,haodd,one_pow]; decide
  obtain h|h := q4_cubic_three_dvd_odd_mod16 (pow_pos ha _) (pow_pos hb _) hodd
    (dvd_pow h3 hu.ne') (Nat.Coprime.pow _ _ hab) hnew
  · right
    apply power_mod4_two_forces_one hw
    rw [←Nat.mod_mod_of_dvd (c^w) (by decide : 4∣16),h.2]
  · left
    apply power_mod4_two_forces_one hv
    rw [←Nat.mod_mod_of_dvd (b^v) (by decide : 4∣16),h.1]

#print axioms q4_cubic_three_dvd_exact
#print axioms q4_cubic_three_dvd_odd_mod16
#print axioms power_mod4_two_forces_one
#print axioms q4_cubic_three_dvd_odd_exponents
def Q4OddCubicSignature (a b c u v w : ℕ) : Prop :=
  ((¬3∣a) → ((b^v)%16=0 ∧ (c^w)%16=1 ∨ (b^v)%16=15 ∧ (c^w)%16=0)) ∧
  ((3∣a) → ((b^v)%16=7 ∧ (c^w)%16=2 ∨ (b^v)%16=14 ∧ (c^w)%16=9) ∧ (v=1 ∨ w=1))

theorem q4_odd_cubic_signature_of_solution {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hodd : a%2=1) (hab : a.Coprime b)
    (he : a^(4*u)+b^(3*v)=c^(3*w)) :
    Q4OddCubicSignature a b c u v w := by
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  have hodd' : (a^u)%2=1 := by rw [Nat.pow_mod,hodd,one_pow]; decide
  constructor
  · intro h3
    have h3' : ¬3∣a^u := fun h => h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
    exact q4_cubic_three_free_odd_mod16 (pow_pos ha _) (pow_pos hb _) hodd'
      h3' (Nat.Coprime.pow _ _ hab) hnew
  · intro h3
    exact ⟨q4_cubic_three_dvd_odd_mod16 (pow_pos ha _) (pow_pos hb _) hodd'
      (dvd_pow h3 hu.ne') (Nat.Coprime.pow _ _ hab) hnew,
      q4_cubic_three_dvd_odd_exponents ha hb hu hv hw hodd h3 hab he⟩

def Q4OddCubicRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u → 0<v → 0<w →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ a%2=1) → Q4OddCubicSignature a b c u v w) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ b%2=1) → Q4OddCubicSignature b a c u v w)

theorem q4_odd_cubic_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    Q4OddCubicRestriction a b c x y z := by
  intro u v w hu hv hw
  constructor
  · rintro ⟨hx,hy,hz,ho⟩
    exact q4_odd_cubic_signature_of_solution ha hb hu hv hw ho hab
      (by rw [←hx,←hy,←hz]; exact he)
  · rintro ⟨hy,hx,hz,ho⟩
    exact q4_odd_cubic_signature_of_solution hb ha hu hv hw ho hab.symm
      (by rw [←hx,←hy,←hz,add_comm]; exact he)

def ExclusaoResidualDescidaQ4ExactOddCubic : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_both_third_iff_odd_cubic :
    ExclusaoResidualDescidaQ4ExactBothThird ↔ ExclusaoResidualDescidaQ4ExactOddCubic := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht
      (q4_odd_cubic_restriction_of_solution ha hb hab hEq) hEq

#print axioms Q4OddCubicSignature
#print axioms q4_odd_cubic_signature_of_solution
#print axioms Q4OddCubicRestriction
#print axioms q4_odd_cubic_restriction_of_solution
#print axioms ExclusaoResidualDescidaQ4ExactOddCubic
#print axioms residual_both_third_iff_odd_cubic
end ATK.BealFermatDescent
