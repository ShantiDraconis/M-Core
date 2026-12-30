import ATK.ParametricReflectionExtraction
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Integral classification of the free product. A center h, target w,
numerator, denominator and effective height are not fixed to conjectural
values. The reconstruction below is a relation, not a proof of RH. -/
namespace ATK.ParametricCore
namespace ReflectiveFibers
open Complex

def W (h s : ℂ) : ℂ := s*(h-s)

theorem reflect_involution (h s : ℂ) : h-(h-s)=s := by ring

theorem conjugation_involution (s : ℂ) : star (star s)=s := by simp

theorem reflection_conjugation (h : ℝ) (s : ℂ) :
    star ((h:ℂ)-s)=(h:ℂ)-star s := by simp

theorem product_reflection (h s : ℂ) : W h (h-s)=W h s := by
  unfold W
  ring

theorem product_conjugation (h s : ℂ) : star (W h s)=W (star h) (star s) := by
  simp [W]

/-- The single quadratic generator, no selected branch. -/
theorem quadratic_generator (h s : ℂ) :
    W h s=h^2/4-(s-h/2)^2 := by unfold W; ring

theorem fiber_equation (h w s : ℂ) :
    W h s=w ↔ (s-h/2)^2=h^2/4-w := by
  rw [quadratic_generator]
  constructor <;> intro H <;> linear_combination -H

theorem fiber_pair (h s t : ℂ) :
    W h s=W h t ↔ s=t ∨ s+t=h := by
  constructor
  · intro he
    have hz : (s-t)*(h-s-t)=0 := by
      unfold W at he
      linear_combination he
    rcases mul_eq_zero.mp hz with hz|hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · exact Or.inr (by linear_combination -hz)
  · rintro (rfl|hz)
    · rfl
    · have ht : t=h-s := by linear_combination hz
      rw [ht,product_reflection]

theorem double_root_iff (h s : ℂ) : W h s=h^2/4 ↔ s=h/2 := by
  rw [fiber_equation,sub_self,pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero]

theorem roots_from_square (h w d s : ℂ) (hd : d^2=h^2/4-w) :
    W h s=w ↔ s=h/2+d ∨ s=h/2-d := by
  rw [fiber_equation,←hd]
  constructor
  · intro he
    have hz : (s-h/2-d)*(s-h/2+d)=0 := by linear_combination he
    rcases mul_eq_zero.mp hz with hz|hz
    · exact Or.inl (by linear_combination hz)
    · exact Or.inr (by linear_combination hz)
  · rintro (rfl|rfl) <;> ring

theorem roots_distinct_iff (h d : ℂ) :
    h/2+d ≠ h/2-d ↔ d≠0 := by
  constructor
  · intro hne hd; apply hne; rw [hd]; ring
  · intro hd he; apply hd; linear_combination he/2

theorem root_exists (q : ℂ) : ∃ d : ℂ, d^2=q := by
  exact IsAlgClosed.exists_pow_nat_eq q (by decide : 0<(2:ℕ))

theorem fiber_surjective (h : ℂ) : Function.Surjective (W h) := by
  intro w
  obtain ⟨d,hd⟩ := root_exists (h^2/4-w)
  exact ⟨h/2+d,(roots_from_square h w d _ hd).mpr (Or.inl rfl)⟩

/-- One double root or precisely two distinct values, reflected in h/2. -/
theorem integral_fiber_classification (h w : ℂ) :
    (w=h^2/4 ∧ ∀ s : ℂ, W h s=w ↔ s=h/2) ∨
    (w≠h^2/4 ∧ ∃ d : ℂ, d≠0 ∧ d^2=h^2/4-w ∧
      h/2+d≠h/2-d ∧ ∀ s : ℂ, W h s=w ↔ s=h/2+d ∨ s=h/2-d) := by
  by_cases hw : w=h^2/4
  · exact Or.inl ⟨hw,fun s => hw ▸ double_root_iff h s⟩
  · obtain ⟨d,hd⟩ := root_exists (h^2/4-w)
    have hn : d≠0 := by
      intro he
      rw [he] at hd
      apply hw
      linear_combination hd
    exact Or.inr ⟨hw,d,hn,hd,(roots_distinct_iff h d).mpr hn,
      fun s => roots_from_square h w d s hd⟩

/-- Polynomial splitting; the repeated factor when d=0 retains multiplicity. -/
theorem quadratic_factorization (h w d s : ℂ) (hd : d^2=h^2/4-w) :
    s^2-h*s+w=(s-(h/2+d))*(s-(h/2-d)) := by linear_combination hd

/-- Replay the earlier free-complex-input producer, not a separate premise. -/
theorem original_reflection_product (F : ℂ) (h t : ℝ) :
    W h (ReflectionExtraction.point F t) =
      ReflectionExtraction.point F t * ReflectionExtraction.reflect F h t := rfl

theorem W_real_part (h : ℝ) (s : ℂ) :
    (W h s).re=s.re*(h-s.re)+s.im^2 := by
  have hs : ReflectionExtraction.point s 0=s := by
    apply Complex.ext <;> simp [ReflectionExtraction.point]
  have he := ReflectionExtraction.product_re s h 0
  rw [← original_reflection_product,hs,add_zero] at he
  exact he

theorem W_imag_part (h : ℝ) (s : ℂ) :
    (W h s).im=s.im*(h-2*s.re) := by
  have hs : ReflectionExtraction.point s 0=s := by
    apply Complex.ext <;> simp [ReflectionExtraction.point]
  have he := ReflectionExtraction.product_im s h 0
  rw [← original_reflection_product,hs,add_zero] at he
  exact he

theorem W_real_iff (h : ℝ) (s : ℂ) :
    (W h s).im=0 ↔ s.im=0 ∨ s.re=h/2 := by
  rw [W_imag_part,mul_eq_zero]
  constructor
  · rintro (he|he)
    · exact Or.inl he
    · exact Or.inr (by linarith)
  · rintro (he|he)
    · exact Or.inl he
    · exact Or.inr (by linarith)

theorem center_iff_nonzero_height (h : ℝ) (s : ℂ) (hy : s.im≠0) :
    (W h s).im=0 ↔ s.re=h/2 := by rw [W_real_iff,or_iff_right hy]

/-- Strictly below the vertex: both preimages real. -/
theorem below_vertex_real (h w : ℝ) (s : ℂ)
    (hw : w<h^2/4) (hs : W h s=(w:ℂ)) :
    s.im=0 := by
  have hi : (W h s).im=0 := by rw [hs,Complex.ofReal_im]
  have hr : (W h s).re=w := by rw [hs,Complex.ofReal_re]
  rcases (W_real_iff h s).mp hi with hy|hx
  · exact hy
  · rw [W_real_part,hx] at hr
    nlinarith [sq_nonneg s.im]

/-- Strictly above the vertex: reflected conjugate pair on the axis. -/
theorem above_vertex_axis (h w : ℝ) (s : ℂ)
    (hw : h^2/4<w) (hs : W h s=(w:ℂ)) :
    s.re=h/2 ∧ s.im≠0 := by
  have hi : (W h s).im=0 := by rw [hs,Complex.ofReal_im]
  have hr : (W h s).re=w := by rw [hs,Complex.ofReal_re]
  have hy : s.im≠0 := by
    intro hy
    rw [W_real_part,hy] at hr
    nlinarith [sq_nonneg (s.re-h/2)]
  exact ⟨(center_iff_nonzero_height h s hy).mp hi,hy⟩

theorem nonreal_fiber_off_axis (h : ℝ) (w s : ℂ)
    (hw : w.im≠0) (hs : W h s=w) :
    s.re≠h/2 ∧ s.im≠0 := by
  rw [←hs,W_imag_part] at hw
  have h1 := left_ne_zero_of_mul hw
  have h2 := right_ne_zero_of_mul hw
  exact ⟨fun he => h2 (by linarith),h1⟩

def U (s : ℂ) : ℝ := Complex.normSq s
def V (h : ℝ) (s : ℂ) : ℝ := Complex.normSq ((h:ℂ)-s)

theorem product_normSq (h : ℝ) (s : ℂ) :
    Complex.normSq (W h s)=U s*V h s := by
  simp [W,U,V,Complex.normSq_mul]

theorem difference_radii (h : ℝ) (s : ℂ) :
    V h s-U s=h*(h-2*s.re) := by
  simp [U,V,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem transverse_im (h : ℝ) (s : ℂ) :
    h*(W h s).im=s.im*(V h s-U s) := by
  rw [W_imag_part,difference_radii]
  ring

theorem transverse_real (h : ℝ) (s : ℂ) :
    2*(W h s).re=h^2-U s-V h s+4*s.im^2 := by
  rw [W_real_part]
  simp [U,V,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem recover_real (h : ℝ) (s : ℂ) (hh : h≠0) :
    s.re=(h^2+U s-V h s)/(2*h) := by
  have he := difference_radii h s
  apply (eq_div_iff (mul_ne_zero (by norm_num) hh)).mpr
  linear_combination he

theorem recover_height (h : ℝ) (s : ℂ) (hd : V h s-U s≠0) :
    s.im=h*(W h s).im/(V h s-U s) := by
  apply (eq_div_iff hd).mpr
  exact (transverse_im h s).symm

theorem equal_radii_iff (h : ℝ) (s : ℂ) :
    U s=V h s ↔ h=0 ∨ s.re=h/2 := by
  have he := difference_radii h s
  constructor
  · intro huv
    have hz : h*(h-2*s.re)=0 := by linarith
    rcases mul_eq_zero.mp hz with h0|h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h0|h0)
    · subst h
      rw [zero_mul] at he
      linarith
    · have hz : h-2*s.re=0 := by linarith
      rw [hz,mul_zero] at he; linarith

theorem denominator_fiber (x A B : ℝ) (hB : B≠0) :
    A/B=x ↔ A=x*B := div_eq_iff hB

theorem every_denominator (x B : ℝ) (hB : B≠0) :
    (x*B)/B=x := (denominator_fiber x _ B hB).mpr rfl

theorem real_ratio_domain : ∀ x : ℝ, ∃ A B : ℝ, B≠0 ∧ A/B=x := by
  intro x; exact ⟨x,1,one_ne_zero,div_one _⟩

theorem ratio_scale_reused (p : RatioPair ℝ) (l : ℝ) (hl : l≠0) :
    (p.scale l hl).value=p.value := RatioPair.value_scale p l hl

/-- Retains the two coordinates of the joint radial/imaginary invariant. -/
theorem transverse_squared (h : ℝ) (s : ℂ) :
    (V h s-U s)^2+4*(W h s).im^2 =
      (h-2*s.re)^2*(h^2+4*s.im^2) := by
  rw [difference_radii,W_imag_part]
  ring

theorem imaginary_unit_fiber (j : ℂ) :
    j^2+1=0 ↔ j=Complex.I ∨ j= -Complex.I := by
  constructor
  · intro hj
    have hz : (j-Complex.I)*(j+Complex.I)=0 := by
      linear_combination hj-Complex.I_sq
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  · rintro (rfl|rfl) <;> simp [Complex.I_sq]

theorem effective_height_surjective (F : ℂ) :
    Function.Surjective (fun t : ℝ => (ReflectionExtraction.point F t).im) := by
  intro y
  exact ⟨y-F.im,by simp [ReflectionExtraction.point]⟩

theorem recover_center_given_point (h s w : ℂ) (hs : s≠0) :
    W h s=w ↔ h=s+w/s := by
  constructor
  · intro he
    unfold W at he
    have hd : w/s=h-s := (div_eq_iff hs).mpr (by linear_combination -he)
    rw [hd]
    ring
  · intro he
    rw [he]
    unfold W
    field_simp
    <;> ring

/-- The nth coefficient is solved from one convolution equation and the
previous coefficients; no independent value for the next coefficient. -/
theorem coefficient_recovery {K : Type*} [Field K]
    (a b c : ℕ → K) (n : ℕ) (hb : b 0≠0)
    (he : (∑ k ∈ Finset.range (n+1), b (n-k)*c k)=a n) :
    c n=(a n-(∑ k ∈ Finset.range n, b (n-k)*c k))/b 0 := by
  rw [Finset.sum_range_succ,Nat.sub_self] at he
  apply (eq_div_iff hb).mpr
  linear_combination he

/-- Orders remain separate, and the normalized coefficient is exact. -/
theorem real_order_ratio (t p q a b : ℝ) (ht : 0<t) (hb : b≠0) :
    (a*t^p)/(b*t^q)=(a/b)*t^(p-q) := by
  rw [Real.rpow_sub ht]
  field_simp [(Real.rpow_pos_of_pos ht _).ne',hb]

theorem order_ratio_comparison (t p q : ℝ) (ht : 0<t) (ht1 : t<1) :
    (t^(p-q)<1 ↔ q<p) ∧ (t^(p-q)=1 ↔ p=q) ∧ (1<t^(p-q) ↔ p<q) := by
  have hl : Real.log t < 0 := Real.log_neg ht ht1
  have he : t^(p-q)=Real.exp (Real.log t*(p-q)) := by
    rw [Real.rpow_def_of_pos ht]
  rw [he,←Real.exp_zero]
  constructor
  · rw [Real.exp_lt_exp]
    constructor <;> intro h
    · by_contra h'
      have hh : 0 ≤ Real.log t*(p-q) := mul_nonneg_of_nonpos_of_nonpos hl.le (by linarith)
      linarith
    · exact mul_neg_of_neg_of_pos hl (by linarith)
  constructor
  · constructor
    · intro heq
      have h := Real.exp_injective heq
      rcases mul_eq_zero.mp h with h|h
      · linarith
      · linarith
    · intro h; rw [h,sub_self,mul_zero]
  · rw [Real.exp_lt_exp]
    constructor <;> intro h
    · by_contra h'
      have hh : Real.log t*(p-q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le (by linarith)
      linarith
    · exact mul_pos_of_neg_of_neg hl (by linarith)

#print axioms real_order_ratio
#print axioms order_ratio_comparison
#print axioms transverse_squared
#print axioms imaginary_unit_fiber
#print axioms effective_height_surjective
#print axioms recover_center_given_point
#print axioms coefficient_recovery
/-- Exact real branches when w is below the vertex. -/
theorem below_fiber_explicit (h w : ℝ) (hw : w≤h^2/4) (s : ℂ) :
    W (h:ℂ) s=(w:ℂ) ↔
      s=(h:ℂ)/2+(Real.sqrt (h^2/4-w):ℂ) ∨
      s=(h:ℂ)/2-(Real.sqrt (h^2/4-w):ℂ) := by
  apply roots_from_square
  have hr := Real.sq_sqrt (show 0≤h^2/4-w by linarith)
  exact_mod_cast hr

/-- Exact conjugate branches above the vertex, retaining both signs. -/
theorem above_fiber_explicit (h w : ℝ) (hw : h^2/4≤w) (s : ℂ) :
    W (h:ℂ) s=(w:ℂ) ↔
      s=(h:ℂ)/2+Complex.I*(Real.sqrt (w-h^2/4):ℂ) ∨
      s=(h:ℂ)/2-Complex.I*(Real.sqrt (w-h^2/4):ℂ) := by
  apply roots_from_square
  rw [mul_pow,Complex.I_sq]
  have hr : (Real.sqrt (w-h^2/4):ℂ)^2=(w:ℂ)-(h:ℂ)^2/4 := by
    exact_mod_cast Real.sq_sqrt (show 0≤w-h^2/4 by linarith)
  rw [hr]
  ring

/-- Explicit reconstruction of the free numerator/denominator and
height once a quadratic root is selected; denominator remains arbitrary. -/
theorem parameter_reconstruction (h w d : ℂ) (hd : d^2=h^2/4-w)
    (s : ℂ) (B : ℝ) (hB : B≠0) :
    W h s=w ∧ (s.re*B)/B=s.re ↔
      s=h/2+d ∨ s=h/2-d := by
  rw [every_denominator _ _ hB,roots_from_square _ _ _ _ hd]
  simp

theorem square_root_I_all (z : ℂ) :
    z^2=Complex.I ↔
    z=(1+Complex.I)/(Real.sqrt 2:ℂ) ∨ z= -((1+Complex.I)/(Real.sqrt 2:ℂ)) := by
  let d : ℂ := (1+Complex.I)/(Real.sqrt 2:ℂ)
  have hr : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hd : d^2=Complex.I := by
    dsimp [d]
    apply (div_pow _ _ _).trans ?_
    rw [hr]
    apply (div_eq_iff (by norm_num : (2:ℂ)≠0)).mpr
    linear_combination Complex.I_sq
  change z^2=Complex.I ↔ z=d ∨ z= -d
  rw [←hd]
  constructor
  · intro he
    have hz : (z-d)*(z+d)=0 := by linear_combination he
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  · rintro (rfl|rfl) <;> ring

theorem I_times_sqrt_I_square (j : ℂ) (hj : j^2=Complex.I) :
    (Complex.I*j)^2= -Complex.I := by rw [mul_pow,Complex.I_sq,hj]; ring

/-- Principal complex power only (the logarithm branch is explicit). -/
theorem I_pow_I_principal :
    Complex.I^Complex.I=(Real.exp (-Real.pi/2):ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (Real.pi:ℂ)/2*Complex.I_sq

#print axioms below_fiber_explicit
#print axioms above_fiber_explicit
#print axioms parameter_reconstruction
#print axioms square_root_I_all
#print axioms I_times_sqrt_I_square
#print axioms I_pow_I_principal
/-- Complete numerator/height fibers for every nonzero denominator.
The two roots are not identified, and B is not fixed. -/
theorem full_ratio_fiber (h w d : ℂ) (hd : d^2=h^2/4-w)
    (A B t : ℝ) (hB : B≠0) :
    W h (⟨A/B,t⟩:ℂ)=w ↔
      (A=(h/2+d).re*B ∧ t=(h/2+d).im) ∨
      (A=(h/2-d).re*B ∧ t=(h/2-d).im) := by
  rw [roots_from_square h w d _ hd]
  constructor
  · rintro (he|he)
    · left
      exact ⟨(div_eq_iff hB).mp (congrArg Complex.re he),congrArg Complex.im he⟩
    · right
      exact ⟨(div_eq_iff hB).mp (congrArg Complex.re he),congrArg Complex.im he⟩
  · rintro (⟨ha,ht⟩|⟨ha,ht⟩)
    · left
      exact Complex.ext ((div_eq_iff hB).mpr ha) ht
    · right
      exact Complex.ext ((div_eq_iff hB).mpr ha) ht

open Filter Set
open scoped Topology

theorem positive_order_limit {d : ℝ} (hd : 0<d) :
    Tendsto (fun t : ℝ => t^d) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hc := Real.continuousAt_rpow_const (0:ℝ) d (Or.inr hd.le)
  rw [ContinuousAt,Real.zero_rpow hd.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

theorem negative_order_limit {d : ℝ} (hd : d<0) :
    Tendsto (fun t : ℝ => t^d) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hp : 0 < -d := by linarith
  have hc : Tendsto (fun t : ℝ => t^(-d)) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨positive_order_limit hp,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos ht _
  have hcomp := tendsto_inv_nhdsGT_zero.comp hc
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (t^(-d))⁻¹=t^d
  rw [← Real.rpow_neg (le_of_lt ht),neg_neg]

theorem equal_order_limit :
    Tendsto (fun t : ℝ => t^(0:ℝ)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) (nhdsWithin 0 (Ioi 0)) (𝓝 1))

#print axioms full_ratio_fiber
#print axioms positive_order_limit
#print axioms negative_order_limit
#print axioms equal_order_limit
/-- Ring form without division: applies to integers or rationals as well
as to complex points, preserving the original domain. -/
theorem integral_quadratic_generator {K : Type*} [CommRing K] (h s : K) :
    4*(s*(h-s))=h^2-(2*s-h)^2 := by ring

/-- Factor pairs with fixed sum and product are unique up to exchange.
This is a genuine domain-independent transport into arithmetic. -/
theorem same_sum_product_iff_swap {K : Type*} [CommRing K] [IsDomain K]
    (a b c d : K) :
    a+b=c+d ∧ a*b=c*d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · rintro ⟨hs,hp⟩
    have hh : (a-c)*(a-d)=0 := by
      calc (a-c)*(a-d) = a^2-a*(c+d)+c*d := by ring
        _ = 0 := by rw [←hs,←hp]; ring
    rcases mul_eq_zero.mp hh with he|he
    · have he' := sub_eq_zero.mp he
      exact Or.inl ⟨he',by linear_combination hs-he'⟩
    · have he' := sub_eq_zero.mp he
      exact Or.inr ⟨he',by linear_combination hs-he'⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

theorem product_zero_exact (h s : ℂ) : W h s=0 ↔ s=0 ∨ s=h := by
  unfold W
  rw [mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (h0|h1)
    · exact Or.inl h0
    · exact Or.inr h1.symm
  · rintro (h0|h1)
    · exact Or.inl h0
    · exact Or.inr h1.symm

theorem zero_point_center_free (h : ℂ) : W h 0=0 := by simp [W]

#print axioms integral_quadratic_generator
#print axioms same_sum_product_iff_swap
#print axioms product_zero_exact
#print axioms zero_point_center_free
/-- Both values of i times a square root of i; no selected square root. -/
theorem I_times_sqrt_I_all (j : ℂ) (hj : j^2=Complex.I) :
    Complex.I*j=(-1+Complex.I)/(Real.sqrt 2:ℂ) ∨
    Complex.I*j= -((-1+Complex.I)/(Real.sqrt 2:ℂ)) := by
  have hn : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  rcases (square_root_I_all j).mp hj with h|h
  · left
    rw [h]
    field_simp [hn]
    linear_combination Complex.I_sq
  · right
    rw [h]
    field_simp [hn]
    linear_combination -Complex.I_sq

/-- Explicit logarithm-indexed branch family evaluated exactly.
Complex.cpow uses only the principal branch above. -/
theorem I_pow_I_log_branch (k : ℤ) :
    Complex.exp (((Real.pi/2+2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I*Complex.I) =
      (Real.exp (-(Real.pi/2+2*Real.pi*(k:ℝ))):ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((Real.pi:ℂ)/2+2*(Real.pi:ℂ)*(k:ℂ))*Complex.I_sq

#print axioms I_times_sqrt_I_all
#print axioms I_pow_I_log_branch
#print axioms reflect_involution
#print axioms conjugation_involution
#print axioms reflection_conjugation
#print axioms product_reflection
#print axioms product_conjugation
#print axioms quadratic_generator
#print axioms fiber_equation
#print axioms fiber_pair
#print axioms double_root_iff
#print axioms roots_from_square
#print axioms roots_distinct_iff
#print axioms root_exists
#print axioms fiber_surjective
#print axioms integral_fiber_classification
#print axioms quadratic_factorization
#print axioms original_reflection_product
#print axioms W_real_part
#print axioms W_imag_part
#print axioms W_real_iff
#print axioms center_iff_nonzero_height
#print axioms below_vertex_real
#print axioms above_vertex_axis
#print axioms nonreal_fiber_off_axis
#print axioms product_normSq
#print axioms difference_radii
#print axioms transverse_im
#print axioms transverse_real
#print axioms recover_real
#print axioms recover_height
#print axioms equal_radii_iff
#print axioms denominator_fiber
#print axioms every_denominator
#print axioms real_ratio_domain
#print axioms ratio_scale_reused
end ReflectiveFibers
end ATK.ParametricCore
