import ATK.ParametricReflectiveFibers

/-! The algebraic kernel of the reciprocal-moment attack.
The full analytic representation requires an independent entire-function
factorization and moment representation. No conclusion about xi is assumed. -/
namespace ATK.ParametricCore.ReflectiveReciprocalMoments
open Complex
open scoped BigOperators

noncomputable def centered (h s : ℂ) : ℂ := (s-h/2)^2

theorem centered_transport (h s : ℂ) :
    centered h s = h^2/4-ReflectiveFibers.W h s := by
  rw [ReflectiveFibers.quadratic_generator]
  unfold centered
  ring

theorem centered_reflect (h s : ℂ) :
    centered h (h-s)=centered h s := by unfold centered; ring

theorem centered_re (h : ℝ) (s : ℂ) :
    (centered h s).re=(s.re-h/2)^2-s.im^2 := by
  simp [centered,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  <;> ring

theorem centered_im (h : ℝ) (s : ℂ) :
    (centered h s).im=2*(s.re-h/2)*s.im := by
  simp [centered,pow_two,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  <;> ring

theorem negative_real_center_iff (h : ℝ) (s : ℂ) :
    ((centered h s).im=0 ∧ (centered h s).re<0) ↔
      s.re=h/2 ∧ s.im≠0 := by
  rw [centered_re,centered_im]
  constructor
  · rintro ⟨hi,hr⟩
    have hn : s.im≠0 := by
      intro he
      rw [he] at hr
      nlinarith [sq_nonneg (s.re-h/2)]
    have hz : 2*(s.re-h/2)=0 := (mul_eq_zero.mp hi).resolve_right hn
    exact ⟨by linarith,hn⟩
  · rintro ⟨he,hn⟩
    rw [he,sub_self]
    constructor
    · ring
    · nlinarith [sq_pos_of_ne_zero hn]

/-- A structured pair of reciprocal roots with oriented imaginary component. -/
def pairMoment (a b : ℝ) (n : ℕ) : ℝ :=
    ((⟨a,b⟩:ℂ)^n).re+((⟨a,-b⟩:ℂ)^n).re

theorem pairMoment_one (a b : ℝ) : pairMoment a b 1=2*a := by
  simp [pairMoment]; ring

theorem pairMoment_two (a b : ℝ) : pairMoment a b 2=2*(a^2-b^2) := by
  simp [pairMoment,pow_two,Complex.mul_re]; ring

theorem pairMoment_three (a b : ℝ) : pairMoment a b 3=2*(a^3-3*a*b^2) := by
  simp [pairMoment,pow_succ,Complex.mul_re,Complex.mul_im]; ring

theorem pair_hankel_exact (a b : ℝ) :
    pairMoment a b 1*pairMoment a b 3-(pairMoment a b 2)^2 =
      -4*b^2*(a^2+b^2) := by
  rw [pairMoment_one,pairMoment_two,pairMoment_three]
  ring

theorem pair_hankel_negative (a b : ℝ) (hb : b≠0) :
    pairMoment a b 1*pairMoment a b 3-(pairMoment a b 2)^2<0 := by
  rw [pair_hankel_exact]
  have hb2 : 0<b^2 := sq_pos_of_ne_zero hb
  have hp : 0<a^2+b^2 := by positivity
  nlinarith [mul_pos hb2 hp]

/-- Every finite positive reciprocal spectrum gives all square tests.
The full infinite limit needs integrability/summability separately. -/
theorem finite_positive_square_test {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (hx : ∀ i ∈ S, 0≤x i) (p : ℝ → ℝ) :
    0≤∑ i ∈ S, x i*(p (x i))^2 := by
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hx i hi) (sq_nonneg _))

/-- General convolution extraction for the logarithmic derivative:
the next coefficient is derived from earlier ones, not an extra unknown. -/
theorem logarithmic_coefficient {F : Type*} [Field F]
    (a c : ℕ → F) (n : ℕ) (h : a 0≠0)
    (he : (∑ k ∈ Finset.range (n+1), a (n-k)*c k)=(n+1:ℕ)*a (n+1)) :
    c n=((n+1:ℕ)*a (n+1)-(∑ k ∈ Finset.range n,a (n-k)*c k))/a 0 :=
  ReflectiveFibers.coefficient_recovery (fun n => (n+1:ℕ)*a (n+1)) a c n h he

/-- Exact countermodel: the first coefficient test holds strictly, but
the polynomial has a nonreal conjugate pair. -/
def exampleK (v : ℂ) : ℂ := v^2+16*v+100

theorem exampleK_nonreal_root :
    exampleK (⟨-8,6⟩:ℂ)=0 ∧ (⟨-8,6⟩:ℂ).im≠0 := by
  constructor
  · apply Complex.ext <;> norm_num [exampleK,pow_two,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im]
  · norm_num

theorem first_test_countermodel : (0:ℝ)<16^2-2*100*1 := by norm_num

theorem exampleK_reciprocal_pair :
    pairMoment (4/50) (3/50) 1=4/25 ∧
    pairMoment (4/50) (3/50) 2=7/1250 ∧
    pairMoment (4/50) (3/50) 3= -11/15625 := by
  rw [pairMoment_one,pairMoment_two,pairMoment_three]
  norm_num

/-- Finite Hausdorff residual; both the scale and complement are preserved. -/
noncomputable def hausdorffAtom (x R : ℝ) (n k : ℕ) : ℝ :=
    x*(x/R)^n*(1-x/R)^k

theorem hausdorffAtom_nonnegative (x R : ℝ) (hR : 0<R)
    (hx : 0≤x) (hxR : x≤R) (n k : ℕ) :
    0≤hausdorffAtom x R n k := by
  have hq : 0≤x/R := div_nonneg hx hR.le
  have hq' : x/R≤1 := (div_le_iff₀ hR).mpr (by simpa using hxR)
  exact mul_nonneg (mul_nonneg hx (pow_nonneg hq n)) (pow_nonneg (sub_nonneg.mpr hq') k)

theorem hausdorffAtom_step (x R : ℝ) (n k : ℕ) :
    hausdorffAtom x R n (k+1)=hausdorffAtom x R n k-hausdorffAtom x R (n+1) k := by
  unfold hausdorffAtom
  rw [pow_succ,pow_succ]
  ring

theorem finite_hausdorff_nonnegative {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (R : ℝ) (hR : 0<R)
    (hx : ∀ i ∈ S, 0≤x i ∧ x i≤R) (n k : ℕ) :
    0≤∑ i ∈ S, hausdorffAtom (x i) R n k := by
  exact Finset.sum_nonneg (fun i hi =>
    hausdorffAtom_nonnegative _ _ hR (hx i hi).1 (hx i hi).2 n k)

theorem finite_hausdorff_step {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (R : ℝ) (n k : ℕ) :
    (∑ i ∈ S, hausdorffAtom (x i) R n (k+1)) =
      (∑ i ∈ S, hausdorffAtom (x i) R n k)-
      (∑ i ∈ S, hausdorffAtom (x i) R (n+1) k) := by
  simp_rw [hausdorffAtom_step]
  rw [Finset.sum_sub_distrib]

/-- The user-proposed family, with the center, deviation and height free. -/
noncomputable def quartet (h d t : ℝ) (s : ℂ) : ℂ :=
  ((s-(h:ℂ)/2-d)^2+(t:ℂ)^2)*((s-(h:ℂ)/2+d)^2+(t:ℂ)^2)

theorem quartet_expand (h d t : ℝ) (s : ℂ) :
    quartet h d t s = centered h s ^ 2+
      2*((t:ℂ)^2-(d:ℂ)^2)*centered h s+((d:ℂ)^2+(t:ℂ)^2)^2 := by
  unfold quartet centered
  ring

theorem quartet_reflect (h d t : ℝ) (s : ℂ) :
    quartet h d t ((h:ℂ)-s)=quartet h d t s := by
  rw [quartet_expand,quartet_expand,centered_reflect]

theorem quartet_conjugate (h d t : ℝ) (s : ℂ) :
    star (quartet h d t s)=quartet h d t (star s) := by
  simp [quartet]

theorem complex_square_shift (u : ℂ) (t : ℝ) :
    u^2+(t:ℂ)^2=(u-Complex.I*(t:ℂ))*(u+Complex.I*(t:ℂ)) := by
  linear_combination (t:ℂ)^2*Complex.I_sq

theorem quartet_roots (h d t : ℝ) (s : ℂ) :
    quartet h d t s=0 ↔
      s=(h:ℂ)/2+d+Complex.I*(t:ℂ) ∨
      s=(h:ℂ)/2+d-Complex.I*(t:ℂ) ∨
      s=(h:ℂ)/2-d+Complex.I*(t:ℂ) ∨
      s=(h:ℂ)/2-d-Complex.I*(t:ℂ) := by
  unfold quartet
  rw [complex_square_shift,complex_square_shift]
  simp only [mul_eq_zero]
  constructor
  · rintro ((H|H)|(H|H))
    · exact Or.inl (by linear_combination H)
    · exact Or.inr (Or.inl (by linear_combination H))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination H)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination H)))
  · rintro (rfl|rfl|rfl|rfl)
    · exact Or.inl (Or.inl (by ring))
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (by ring))

theorem quartet_off_axis (h d t : ℝ) (hd : d≠0) (ht : t≠0)
    (s : ℂ) (hs : quartet h d t s=0) : s.re≠h/2 ∧ s.im≠0 := by
  rcases (quartet_roots h d t s).mp hs with rfl|rfl|rfl|rfl <;>
    constructor <;> simp [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,hd,ht]

theorem exampleK_reciprocal_root :
    -((⟨-8,6⟩:ℂ)⁻¹)=(⟨4/50,3/50⟩:ℂ) := by
  apply Complex.ext <;> norm_num [Complex.inv_re,Complex.inv_im,Complex.normSq_apply]

end ATK.ParametricCore.ReflectiveReciprocalMoments

#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.centered_transport
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.centered_reflect
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.centered_re
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.centered_im
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.negative_real_center_iff
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.pairMoment_one
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.pairMoment_two
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.pairMoment_three
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.pair_hankel_exact
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.pair_hankel_negative
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.finite_positive_square_test
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.logarithmic_coefficient
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.exampleK_nonreal_root
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.first_test_countermodel
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.exampleK_reciprocal_pair
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.hausdorffAtom_nonnegative
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.hausdorffAtom_step
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.finite_hausdorff_nonnegative
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.finite_hausdorff_step

#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.quartet_expand
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.quartet_reflect
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.quartet_conjugate
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.complex_square_shift
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.quartet_roots

#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.quartet_off_axis
#print axioms ATK.ParametricCore.ReflectiveReciprocalMoments.exampleK_reciprocal_root
