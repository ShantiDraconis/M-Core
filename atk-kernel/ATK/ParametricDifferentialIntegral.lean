import ATK.ParametricCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Exact differential/integral compatibility and weighted functional Gram
dependencies. Intervals, weights, functions, and parameters remain symbolic. -/
namespace ATK.ParametricCore
namespace DifferentialIntegral
open scoped BigOperators
open MeasureTheory Set Filter Topology

noncomputable def momentSum {n : ℕ} (theta : Fin n → ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, theta i t^k

theorem momentSum_derivative {n : ℕ} (theta : Fin n → ℝ → ℝ) (d : Fin n → ℝ)
    (k : ℕ) (t : ℝ) (h : ∀ i, HasDerivAt (theta i) (d i) t) :
    HasDerivAt (momentSum theta k) (∑ i, (k:ℝ)*theta i t^(k-1)*d i) t := by
  unfold momentSum
  exact HasDerivAt.fun_sum (fun i _ => (h i).pow k)

/-- FTC does not fix either endpoint, and keeps every individual boundary term. -/
theorem momentSum_integral {n : ℕ} (theta d : Fin n → ℝ → ℝ) (k : ℕ) (a b : ℝ)
    (h : ∀ i t, HasDerivAt (theta i) (d i t) t)
    (hi : IntervalIntegrable (fun t => ∑ i, (k:ℝ)*theta i t^(k-1)*d i t) volume a b) :
    (∫ t in a..b, ∑ i, (k:ℝ)*theta i t^(k-1)*d i t) =
      momentSum theta k b-momentSum theta k a := by
  have hd : ∀ t, HasDerivAt (momentSum theta k)
      (∑ i, (k:ℝ)*theta i t^(k-1)*d i t) t :=
    fun t => momentSum_derivative theta (fun i => d i t) k t (fun i => h i t)
  have he : deriv (momentSum theta k) = fun t => ∑ i, (k:ℝ)*theta i t^(k-1)*d i t :=
    funext fun t => (hd t).deriv
  rw [←he]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => (hd t).differentiableAt)
    (by rw [he]; exact hi)

/-- All coefficients are unknown. Equality of primitives on a neighborhood
forces equality of their weighted densities at its center. -/
theorem primitive_derivative_eq (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a x mu nu : ℝ)
    (he : (fun u => mu*(∫ t in a..u, f t)) =ᶠ[𝓝 x]
      (fun u => nu*(∫ t in a..u, g t))) :
    mu*f x=nu*g x := by
  have hmf : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_univ (fun y _ => hf.continuousAt) x (mem_univ x)
  have hmg : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_univ (fun y _ => hg.continuousAt) x (mem_univ x)
  have hdf := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hmf hf.continuousAt).const_mul mu
  have hdg := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
    hmg hg.continuousAt).const_mul nu
  exact (hdf.congr_of_eventuallyEq he.symm).unique hdg

theorem logarithmic_exponent_relation (f g mu nu alpha beta : ℝ)
    (hf : 0<f) (hg : 0<g) (hm : 0 < mu) (hn : 0 < nu)
    (h : mu*f^alpha=nu*g^beta) :
    alpha*Real.log f-beta*Real.log g=Real.log (nu/mu) := by
  have hh := congrArg Real.log h
  rw [Real.log_mul hm.ne' (Real.rpow_pos_of_pos hf _).ne',
    Real.log_mul hn.ne' (Real.rpow_pos_of_pos hg _).ne',
    Real.log_rpow hf,Real.log_rpow hg] at hh
  rw [Real.log_div hn.ne' hm.ne']
  linarith

theorem exponent_ratio_two_points (fu fv gu gv mu nu alpha beta : ℝ)
    (hfu : 0 < fu) (hfv : 0 < fv) (hgu : 0 < gu) (hgv : 0 < gv)
    (hm : 0 < mu) (hn : 0 < nu) (hb : beta≠0)
    (hu : mu*fu^alpha=nu*gu^beta) (hv : mu*fv^alpha=nu*gv^beta)
    (hl : Real.log (fu/fv)≠0) :
    alpha/beta=Real.log (gu/gv)/Real.log (fu/fv) := by
  have h1 := logarithmic_exponent_relation fu gu mu nu alpha beta hfu hgu hm hn hu
  have h2 := logarithmic_exponent_relation fv gv mu nu alpha beta hfv hgv hm hn hv
  rw [Real.log_div hfu.ne' hfv.ne'] at hl
  rw [Real.log_div hfu.ne' hfv.ne',Real.log_div hgu.ne' hgv.ne']
  apply (div_eq_div_iff hb hl).mpr
  linarith [h1,h2]

/-- Differential ratio from a locally constant logarithmic relation. -/
theorem logarithmic_derivative_ratio (f g : ℝ → ℝ) (x df dg alpha beta c : ℝ)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (hf0 : f x≠0) (hg0 : g x≠0)
    (he : (fun t => alpha*Real.log (f t)-beta*Real.log (g t)) =ᶠ[𝓝 x] (fun _ => c)) :
    alpha*(df/f x)=beta*(dg/g x) := by
  have hd := ((hf.log hf0).const_mul alpha).sub ((hg.log hg0).const_mul beta)
  have hz := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const x c)
  linarith

theorem exponent_ratio_differential (f g : ℝ → ℝ) (x df dg alpha beta c : ℝ)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (hf0 : f x≠0) (hg0 : g x≠0) (hb : beta≠0) (hd : df≠0)
    (he : (fun t => alpha*Real.log (f t)-beta*Real.log (g t)) =ᶠ[𝓝 x] (fun _ => c)) :
    alpha/beta=f x*dg/(g x*df) := by
  have hh := logarithmic_derivative_ratio f g x df dg alpha beta c hf hg hf0 hg0 he
  field_simp [hf0,hg0] at hh
  apply (div_eq_div_iff hb (mul_ne_zero hg0 hd)).mpr
  linear_combination hh

noncomputable def gram {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ) (a b : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ t in a..b, theta i t*theta j t*w t

noncomputable def combo {n : ℕ} (theta : Fin n → ℝ → ℝ) (v : Fin n → ℝ) (t : ℝ) :=
  ∑ i, v i*theta i t

theorem combo_continuous {n : ℕ} (theta : Fin n → ℝ → ℝ) (v : Fin n → ℝ)
    (ht : ∀ i, Continuous (theta i)) : Continuous (combo theta v) := by
  unfold combo
  fun_prop

theorem gram_symmetric {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ) (a b : ℝ) :
    (gram theta w a b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change (∫ t in a..b, theta j t*theta i t*w t)=(∫ t in a..b, theta i t*theta j t*w t)
  congr 1
  funext t
  ring

theorem gram_quadratic_exact {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ)
    (a b : ℝ) (v : Fin n → ℝ) (ht : ∀ i,Continuous (theta i)) (hw : Continuous w) :
    v ⬝ᵥ (gram theta w a b).mulVec v = ∫ t in a..b, (combo theta v t)^2*w t := by
  calc
    v ⬝ᵥ (gram theta w a b).mulVec v =
      ∑ i : Fin n, ∑ j : Fin n, ∫ t in a..b, (v i*v j)*(theta i t*theta j t*w t) := by
      simp only [dotProduct,Matrix.mulVec,gram]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = ∫ t in a..b, ∑ i : Fin n, ∑ j : Fin n,
        (v i*v j)*(theta i t*theta j t*w t) := by
      rw [intervalIntegral.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_finset_sum]
        intro j _
        exact (by fun_prop : Continuous (fun t => (v i*v j)*(theta i t*theta j t*w t))).intervalIntegrable a b
      · intro i _
        exact (by fun_prop : Continuous (fun t => ∑ j : Fin n,
          (v i*v j)*(theta i t*theta j t*w t))).intervalIntegrable a b
    _ = ∫ t in a..b, (combo theta v t)^2*w t := by
      apply intervalIntegral.integral_congr
      intro t _
      change (∑ i : Fin n, ∑ j : Fin n, (v i*v j)*(theta i t*theta j t*w t))=(∑ i : Fin n, v i*theta i t)^2*w t
      rw [pow_two,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem gram_posSemidef {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ)
    {a b : ℝ} (hab : a≤b) (ht : ∀ i,Continuous (theta i)) (hw : Continuous w)
    (hn : ∀ t ∈ Icc a b,0≤w t) : (gram theta w a b).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨gram_symmetric theta w a b,?_⟩
  intro v
  change 0 ≤ v ⬝ᵥ (gram theta w a b).mulVec v
  rw [gram_quadratic_exact theta w a b v ht hw]
  exact intervalIntegral.integral_nonneg hab (fun t h => mul_nonneg (sq_nonneg _) (hn t h))

/-- Positive weights and a nondegenerate compact interval transform exact
integral nullity into pointwise functional nullity, not just an approximation. -/
theorem weighted_square_zero_iff (f w : ℝ → ℝ) {a b : ℝ}
    (hab : a<b) (hf : Continuous f) (hw : Continuous w)
    (hp : ∀ t ∈ Icc a b,0<w t) :
    (∫ t in a..b, f t^2*w t)=0 ↔ ∀ t ∈ Icc a b, f t=0 := by
  constructor
  · intro hi t ht
    by_contra hz
    have hpos : 0<∫ u in a..b, f u^2*w u :=
      intervalIntegral.integral_pos hab (by fun_prop)
        (fun u hu => mul_nonneg (sq_nonneg _) (hp u ⟨hu.1.le,hu.2⟩).le)
        ⟨t,ht,mul_pos (sq_pos_of_ne_zero hz) (hp t ht)⟩
    rw [hi] at hpos
    exact (lt_irrefl _ hpos)
  · intro h
    calc
      (∫ t in a..b, f t^2*w t) = ∫ t in a..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        change f t^2*w t=0
        rw [h t ht]
        ring
      _ = 0 := by simp

theorem gram_kernel_iff {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ)
    {a b : ℝ} (hab : a<b) (ht : ∀ i,Continuous (theta i)) (hw : Continuous w)
    (hp : ∀ t ∈ Icc a b,0<w t) (v : Fin n → ℝ) :
    (gram theta w a b).mulVec v=0 ↔ ∀ t ∈ Icc a b,combo theta v t=0 := by
  have hs := gram_posSemidef theta w hab.le ht hw (fun t ht => (hp t ht).le)
  have hh : v ⬝ᵥ (gram theta w a b).mulVec v=0 ↔
      (gram theta w a b).mulVec v=0 := hs.dotProduct_mulVec_zero_iff
  rw [←hh,gram_quadratic_exact theta w a b v ht hw]
  exact weighted_square_zero_iff _ _ hab (combo_continuous theta v ht) hw hp

theorem gram_det_zero_iff {n : ℕ} (theta : Fin n → ℝ → ℝ) (w : ℝ → ℝ)
    {a b : ℝ} (hab : a<b) (ht : ∀ i,Continuous (theta i)) (hw : Continuous w)
    (hp : ∀ t ∈ Icc a b,0<w t) :
    (gram theta w a b).det=0 ↔ ∃ v : Fin n → ℝ, v≠0 ∧
      ∀ t ∈ Icc a b,combo theta v t=0 := by
  rw [←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,hv,hk⟩
    exact ⟨v,hv,(gram_kernel_iff theta w hab ht hw hp v).mp hk⟩
  · rintro ⟨v,hv,hk⟩
    exact ⟨v,hv,(gram_kernel_iff theta w hab ht hw hp v).mpr hk⟩

/-- No independent nonzero guard for the Gram residual is needed when
pointwise difference is demonstrated. -/
theorem pair_integral_zero_iff (f g w : ℝ → ℝ) {a b : ℝ} (hab : a<b)
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (hp : ∀ t ∈ Icc a b,0<w t) :
    (∫ t in a..b, (f t-g t)^2*w t)=0 ↔ ∀ t ∈ Icc a b, f t=g t := by
  simpa only [sub_eq_zero] using weighted_square_zero_iff (fun t => f t-g t) w hab (hf.sub hg) hw hp

#print axioms momentSum_derivative
#print axioms momentSum_integral
#print axioms primitive_derivative_eq
#print axioms logarithmic_exponent_relation
#print axioms exponent_ratio_two_points
#print axioms logarithmic_derivative_ratio
#print axioms exponent_ratio_differential
#print axioms combo_continuous
#print axioms gram_symmetric
#print axioms gram_quadratic_exact
#print axioms gram_posSemidef
#print axioms weighted_square_zero_iff
#print axioms gram_kernel_iff
#print axioms gram_det_zero_iff
#print axioms pair_integral_zero_iff
end DifferentialIntegral
end ATK.ParametricCore
