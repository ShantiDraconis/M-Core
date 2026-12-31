import ATK.BealQ4CubicLiftSupport20261231
import ATK.DarmonMerelSeis

namespace ATK.BealFermatDescent
set_option maxHeartbeats 1000000

private theorem sq_factor {x y d : ℕ} (hc : x.Coprime y) (h : x*y=d^2) :
    ∃ u : ℕ, x=u^2 :=
  exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hc) h

private theorem sq_factor_three_free {x y d : ℕ} (hc : x.Coprime y)
    (he : x*y=3*d^2) (h3 : ¬3∣x) : ∃ u : ℕ, x=u^2 := by
  have hy : 3∣y := ((by decide : Nat.Prime 3).dvd_mul.mp
    (by rw [he]; exact dvd_mul_right 3 _)).resolve_left h3
  obtain ⟨k,hk⟩ := hy
  have hcop : x.Coprime k := hc.coprime_dvd_right (by rw [hk]; exact dvd_mul_left k 3)
  have he' : x*k=d^2 := by rw [hk] at he; nlinarith
  exact sq_factor hcop he'

private theorem sq_factor_three_dvd {x y d : ℕ} (hc : x.Coprime y)
    (he : x*y=3*d^2) (h3 : 3∣x) : ∃ u : ℕ, x=3*u^2 := by
  obtain ⟨k,hk⟩ := h3
  have hcop : k.Coprime y := (hc.symm.coprime_dvd_right (by rw [hk]; exact dvd_mul_left k 3)).symm
  have he' : k*y=d^2 := by rw [hk] at he; nlinarith
  obtain ⟨u,hu⟩ := sq_factor hcop he'
  exact ⟨u,by rw [hk,hu]⟩

private theorem coprime_diff_sum {m n : ℕ} (hnm : n < m)
    (hc : m.Coprime n) (hp : m % 2 ≠ n % 2) :
    (m-n).Coprime (m+n) := by
  have h1 : Nat.gcd (m-n) (m+n) ∣ 2*m := by
    have h := Nat.dvd_add (Nat.gcd_dvd_left (m-n) (m+n)) (Nat.gcd_dvd_right (m-n) (m+n))
    rwa [show m-n+(m+n)=2*m by omega] at h
  have h2 : Nat.gcd (m-n) (m+n) ∣ 2*n := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (m-n) (m+n)) (Nat.gcd_dvd_left (m-n) (m+n))
    rwa [show m+n-(m-n)=2*n by omega] at h
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at h3
  rcases (Nat.dvd_prime Nat.prime_two).mp h3 with he|he
  · exact he
  · have h := Nat.gcd_dvd_right (m-n) (m+n)
    rw [he] at h
    exfalso
    omega

/-- The four pairwise-coprime Pythagorean factors force all the coefficient
three into the second parameter. No modular restriction is assumed. -/
theorem area_three_parameter_descent {m n d : ℕ} (hn : 0 < n) (hnm : n < m)
    (hc : m.Coprime n) (hp : m % 2 ≠ n % 2)
    (he : m*n*(m-n)*(m+n)=3*d^2) :
    ∃ A B C D : ℕ, 0<A ∧ 0<B ∧ 0<D ∧ A^2+B^2=C^2 ∧ A*B=6*D^2 ∧ C < m^2+n^2 := by
  have hm : 0 < m := by omega
  have hmd : m.Coprime (m-n) := by
    have he : m=n+(m-n) := by omega
    have h := (Nat.coprime_sub_self_right hnm.le).mpr hc.symm
    have h' := (Nat.coprime_add_self_left (m:=n) (n:=m-n)).mpr h
    rwa [←he] at h'
  have hnd : n.Coprime (m-n) := by rw [Nat.coprime_sub_self_right (show n ≤ m by omega)]; exact hc.symm
  have hms : m.Coprime (m+n) := by simpa using hc
  have hns : n.Coprime (m+n) := by rw [add_comm]; simpa using hc.symm
  have hds : (m-n).Coprime (m+n) := coprime_diff_sum hnm hc hp
  have hM : m.Coprime (n*(m-n)*(m+n)) := (hc.mul_right hmd).mul_right hms
  have hN : n.Coprime (m*(m-n)*(m+n)) := (hc.symm.mul_right hnd).mul_right hns
  have hDiff : (m-n).Coprime (m*n*(m+n)) := (hmd.symm.mul_right hnd.symm).mul_right hds
  have hSum : (m+n).Coprime (m*n*(m-n)) := (hms.symm.mul_right hns.symm).mul_right hds.symm
  have eM : m*(n*(m-n)*(m+n))=3*d^2 := by rw [←he]; ring
  have eN : n*(m*(m-n)*(m+n))=3*d^2 := by rw [←he]; ring
  have eD : (m-n)*(m*n*(m+n))=3*d^2 := by rw [←he]; ring
  have eS : (m+n)*(m*n*(m-n))=3*d^2 := by rw [←he]; ring
  have hp3 : Nat.Prime 3 := by decide
  have no_pair {x y : ℕ} (hxy : x.Coprime y) (hx : 3∣x) : ¬3∣y := by
    intro hy
    have h := Nat.dvd_gcd hx hy
    rw [hxy.gcd_eq_one] at h
    exact hp3.not_dvd_one h
  have square_unit_mod3 {x y : ℕ} (hx : x=y^2) (h3 : ¬3∣x) : x%3=1 := by
    rw [hx,Nat.pow_mod]
    have hy : y%3=1 ∨ y%3=2 := by
      have hn : y%3 ≠ 0 := fun h => h3 (by rw [hx]; exact dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h) (by decide))
      omega
    rcases hy with h|h <;> simp [h]
  have hm3 : ¬3∣m := by
    intro hm3
    have hn3 := no_pair hc hm3
    have hd3 := no_pair hmd hm3
    obtain ⟨v,hv⟩ := sq_factor_three_free hN eN hn3
    obtain ⟨w,hw⟩ := sq_factor_three_free hDiff eD hd3
    have hnmod := square_unit_mod3 hv hn3
    have hdmod := square_unit_mod3 hw hd3
    have h := Nat.dvd_iff_mod_eq_zero.mp hm3
    have hm' : m=n+(m-n) := by omega
    rw [hm',Nat.add_mod,hnmod,hdmod] at h
    norm_num at h
  have hs3 : ¬3∣m+n := by
    intro hs3
    have hn3 := no_pair hns.symm hs3
    obtain ⟨u,hu⟩ := sq_factor_three_free hM eM hm3
    obtain ⟨v,hv⟩ := sq_factor_three_free hN eN hn3
    have hm1 := square_unit_mod3 hu hm3
    have hn1 := square_unit_mod3 hv hn3
    have h := Nat.dvd_iff_mod_eq_zero.mp hs3
    rw [Nat.add_mod,hm1,hn1] at h
    norm_num at h
  have hd3 : ¬3∣m-n := by
    intro hd3
    have hn3 := no_pair hnd.symm hd3
    obtain ⟨u,hu⟩ := sq_factor_three_free hM eM hm3
    obtain ⟨v,hv⟩ := sq_factor_three_free hN eN hn3
    obtain ⟨w,hw⟩ := sq_factor_three_free hSum eS hs3
    have hm1 := square_unit_mod3 hu hm3
    have hn1 := square_unit_mod3 hv hn3
    have hs1 := square_unit_mod3 hw hs3
    rw [Nat.add_mod,hm1,hn1] at hs1
    norm_num at hs1
  have hn3 : 3∣n := by
    have hh : 3∣m*n*(m-n)*(m+n) := by rw [he]; exact dvd_mul_right 3 _
    exact (hp3.dvd_mul.mp ((hp3.dvd_mul.mp ((hp3.dvd_mul.mp hh).resolve_right hs3)).resolve_right hd3)).resolve_left hm3
  obtain ⟨u,hu⟩ := sq_factor_three_dvd hN eN hn3
  obtain ⟨t,ht⟩ := sq_factor_three_free hM eM hm3
  obtain ⟨X,hX⟩ := sq_factor_three_free hSum eS hs3
  obtain ⟨Y,hY⟩ := sq_factor_three_free hDiff eD hd3
  have hu0 : 0 < u := by
    by_contra h
    have hz : u=0 := by omega
    rw [hz] at hu
    simp at hu
    omega
  have hXY : Y < X := by
    by_contra h
    have hle := Nat.pow_le_pow_left (show X ≤ Y by omega) 2
    omega
  have hXYsum : (X+Y)^2+(X-Y)^2=(2*t)^2 := by
    have h1 : X=Y+(X-Y) := by omega
    rw [← Nat.cast_inj (R:=ℤ)]
    push_cast [Nat.cast_sub hXY.le]
    have h1' : (X:ℤ)^2+(Y:ℤ)^2=2*(t:ℤ)^2 := by
      exact_mod_cast (show X^2+Y^2=2*t^2 by omega)
    linear_combination 2*h1'
  have harea : (X+Y)*(X-Y)=6*u^2 := by
    have h1 : X=Y+(X-Y) := by omega
    rw [← Nat.cast_inj (R:=ℤ)]
    push_cast [Nat.cast_sub hXY.le]
    have h1' : (X:ℤ)^2-(Y:ℤ)^2=6*(u:ℤ)^2 := by
      have h' : X^2=Y^2+6*u^2 := by omega
      have h'' : (X:ℤ)^2=(Y:ℤ)^2+6*(u:ℤ)^2 := by exact_mod_cast h'
      linear_combination h''
    linear_combination h1'
  have hsmall : 2*t < m^2+n^2 := by
    have ht0 : 0 < t := by
      by_contra h
      have hz : t=0 := by omega
      rw [hz] at ht
      simp at ht
      omega
    have ht2 : 2*t ≤ 2*m := by nlinarith only [ht,ht0]
    have hm2 : 2 ≤ m := by omega
    have hmsq : 2*m ≤ m^2 := by nlinarith only [hm2]
    have hn2 : 0 < n^2 := by positivity
    omega
  exact ⟨X+Y,X-Y,2*t,u,by omega,by omega,hu0,hXYsum,harea,hsmall⟩

#print axioms area_three_parameter_descent


private theorem area_three_primitive_odd_descent {a b c d : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a.Coprime b) (haodd : a%2=1)
    (ht : a^2+b^2=c^2) (he : a*b=6*d^2) :
    ∃ A B C D : ℕ, 0<A ∧ 0<B ∧ 0<D ∧ A^2+B^2=C^2 ∧ A*B=6*D^2 ∧ C < c := by
  have htri : PythagoreanTriple (a:ℤ) (b:ℤ) (c:ℤ) := by
    unfold PythagoreanTriple
    have hx : (a:ℤ)^2+(b:ℤ)^2=(c:ℤ)^2 := by exact_mod_cast ht
    linear_combination hx
  have hgcd : Int.gcd (a:ℤ) (b:ℤ)=1 := by rw [Int.gcd_natCast_natCast]; exact hab
  have hpar : (a:ℤ)%2=1 := by exact_mod_cast haodd
  obtain ⟨m,n,hx,hy,hz,hmn,hpar2,hm0⟩ :=
    PythagoreanTriple.coprime_classification' htri hgcd hpar (by exact_mod_cast hc)
  have hmpos : 0 < m := by
    rcases hm0.lt_or_eq with h|h
    · exact h
    · rw [←h] at hy
      norm_num at hy
      exact False.elim (by omega)
  have hnpos : 0 < n := by
    by_contra hn
    have h1 : 2*m*n≤0 := by nlinarith
    omega
  have hnm : n < m := by
    by_contra hh
    have h1 : m^2-n^2≤0 := by
      have := mul_nonneg (show 0 ≤ n-m by omega) (show 0 ≤ n+m by omega)
      nlinarith
    omega
  obtain ⟨M,rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le hnpos.le
  have hNM : N < M := by exact_mod_cast hnm
  have hN0 : 0 < N := by exact_mod_cast hnpos
  have hcop : M.Coprime N := by rwa [Int.gcd_natCast_natCast] at hmn
  have hparN : M % 2 ≠ N % 2 := by omega
  have hA : a=(M-N)*(M+N) := by
    rw [←Nat.cast_inj (R:=ℤ)]
    push_cast [Nat.cast_sub hNM.le]
    linear_combination hx
  have hB : b=2*M*N := by exact_mod_cast hy
  have hC : c=M^2+N^2 := by exact_mod_cast hz
  have hArea : M*N*(M-N)*(M+N)=3*d^2 := by
    rw [hA,hB] at he
    nlinarith only [he]
  simpa only [hC] using area_three_parameter_descent hN0 hNM hcop hparN hArea

private theorem area_three_primitive_descent {a b c d : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (ht : a^2+b^2=c^2) (he : a*b=6*d^2) :
    ∃ A B C D : ℕ, 0<A ∧ 0<B ∧ 0<D ∧ A^2+B^2=C^2 ∧ A*B=6*D^2 ∧ C < c := by
  by_cases hao : a%2=1
  · exact area_three_primitive_odd_descent ha hb hc hab hao ht he
  · have hbo : b%2=1 := by
      by_contra h
      have h2a : 2∣a := by omega
      have h2b : 2∣b := by omega
      have hh := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at hh
      exact (by decide : ¬2∣(1:ℕ)) hh
    exact area_three_primitive_odd_descent hb ha hc hab.symm hbo
      (by rw [add_comm]; exact ht) (by rw [mul_comm]; exact he)

private theorem area_three_nonprimitive_descent {a b c d : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hab : ¬a.Coprime b)
    (ht : a^2+b^2=c^2) (he : a*b=6*d^2) :
    ∃ A B C D : ℕ, 0<A ∧ 0<B ∧ 0<D ∧ A^2+B^2=C^2 ∧ A*B=6*D^2 ∧ C < c := by
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
  obtain ⟨A,hA⟩ := hpa
  obtain ⟨B,hB⟩ := hpb
  have hpc : p∣c := hp.dvd_of_dvd_pow (n:=2) (by
    rw [←ht,hA,hB,mul_pow,mul_pow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _) (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _))
  have hpp : p^2∣6*d^2 := ⟨A*B,by rw [←he,hA,hB]; ring⟩
  have hpd : p∣d := by
    by_contra h
    have hcop : (p^2).Coprime (d^2) := Nat.Coprime.pow _ _ (hp.coprime_iff_not_dvd.mpr h)
    have h6 : p^2∣6 := hcop.dvd_of_dvd_mul_right hpp
    have hle := Nat.le_of_dvd (by decide : 0<6) h6
    have hp2 := hp.two_le
    have hpeq : p=2 := by nlinarith only [hle,hp2]
    rw [hpeq] at h6
    exact (by decide : ¬(2:ℕ)^2∣6) h6
  obtain ⟨C,hC⟩ := hpc
  obtain ⟨D,hD⟩ := hpd
  have hA0 : 0<A := by rw [hA] at ha; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul ha.ne')
  have hB0 : 0<B := by rw [hB] at hb; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hb.ne')
  have hC0 : 0<C := by rw [hC] at hc; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hc.ne')
  have hD0 : 0<D := by rw [hD] at hd; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hd.ne')
  have hT : A^2+B^2=C^2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hp.ne_zero)).mp
    rw [hA,hB,hC] at ht
    linear_combination ht
  have hE : A*B=6*D^2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hp.ne_zero)).mp
    rw [hA,hB,hD] at he
    linear_combination he
  have hsmall : C < c := by rw [hC]; exact lt_mul_of_one_lt_left hC0 hp.one_lt
  exact ⟨A,B,C,D,hA0,hB0,hD0,hT,hE,hsmall⟩

/-- Classical non-congruent-number theorem, reproduced natively by infinite
descent on the integer hypotenuse. -/
theorem no_integer_triangle_area_three_square {a b c d : ℕ}
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (ht : a^2+b^2=c^2) :
    a*b ≠ 6*d^2 := by
  induction c using Nat.strong_induction_on generalizing a b d with
  | h c ih =>
    intro he
    have hc : 0<c := by
      by_contra hn
      have hz : c=0 := by omega
      rw [hz] at ht
      have hpos : 0<a^2 := by positivity
      omega
    have desc : ∃ A B C D : ℕ, 0<A ∧ 0<B ∧ 0<D ∧ A^2+B^2=C^2 ∧ A*B=6*D^2 ∧ C < c := by
      by_cases h : a.Coprime b
      · exact area_three_primitive_descent ha hb hc h ht he
      · exact area_three_nonprimitive_descent ha hb hc hd h ht he
    obtain ⟨A,B,C,D,hA,hB,hD,hT,hE,hC⟩ := desc
    exact ih C hC hA hB hD hT hE

/-- Direct obstruction x⁴−y⁴=3z²; converts to the positive triangle
(x⁴−y⁴,2x²y²,x⁴+y⁴) and preserves its exact area. -/
theorem no_fourth_diff_three_square {x y z : ℕ} (hy : 0<y) (hz : 0<z) :
    x^4 ≠ y^4+3*z^2 := by
  intro h
  have hx : 0<x := by
    by_contra hn
    have h0 : x=0 := by omega
    rw [h0] at h
    have hp : 0<y^4 := by positivity
    omega
  have htri : (3*z^2)^2+(2*x^2*y^2)^2=(x^4+y^4)^2 := by
    nlinarith only [h,congrArg (fun t : ℕ => t*(x^4+y^4)) h,
      congrArg (fun t : ℕ => t*(3*z^2)) h,congrArg (fun t : ℕ => t*y^4) h]
  exact no_integer_triangle_area_three_square (a:=3*z^2) (b:=2*x^2*y^2) (d:=x*y*z)
    (by positivity) (by positivity) (by positivity) htri (by ring)

/-- Entire third-free branch with both cubic lift exponents even is empty,
not just a finite modular subclass. -/
theorem q4_three_free_both_even_no_solution {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h3 : ¬3∣a) (hab : a.Coprime b) (hve : 2∣v) (hwe : 2∣w) :
    a^(4*u)+b^(3*v) ≠ c^(3*w) := by
  intro he
  obtain ⟨j,hj⟩ := hve
  obtain ⟨k,hk⟩ := hwe
  have hB : b^v=(b^j)^2 := by rw [hj,←pow_mul,mul_comm]
  have hC : c^w=(c^k)^2 := by rw [hk,←pow_mul,mul_comm]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact he
  have h3' : ¬3∣a^u := fun h => h3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  obtain ⟨r,s,hr,hs,hc',hq,hA⟩ := q4_cubic_three_free_exact (pow_pos ha _) (pow_pos hb _) h3'
    (Nat.Coprime.pow _ _ hab) hnew
  have hmain : s^4=(r^2)^4+3*((b^j)*(c^k))^2 := by
    rw [hB,hC] at hc' hq
    nlinarith only [hq,hc',congrArg (fun t : ℕ => t*((c^k)^2)) hc',
      congrArg (fun t : ℕ => t*((b^j)^2)) hc',congrArg (fun t : ℕ => t*r^4) hc']
  exact no_fourth_diff_three_square (by positivity : 0<r^2) (by positivity : 0<(b^j)*(c^k)) hmain

#print axioms no_integer_triangle_area_three_square
#print axioms no_fourth_diff_three_square
#print axioms q4_three_free_both_even_no_solution

/-- Combining the already-proved parity obstruction for the third-divisible
branch, all odd quartic bases with both cubic lifts even are excluded. -/
theorem q4_odd_both_even_no_solution {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (haodd : a%2=1) (hab : a.Coprime b) (hve : 2∣v) (hwe : 2∣w) :
    a^(4*u)+b^(3*v) ≠ c^(3*w) := by
  intro he
  have h3 := (q4_cubic_even_cubic_lifts_odd_fourth ha hb hu hv hw haodd hve hwe hab he).1
  exact q4_three_free_both_even_no_solution ha hb hc h3 hab hve hwe he

#print axioms q4_odd_both_even_no_solution
end ATK.BealFermatDescent
