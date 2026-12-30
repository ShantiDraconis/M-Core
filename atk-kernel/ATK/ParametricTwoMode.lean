import ATK.ParametricDifferentialIntegral

/-! Autonomous extraction for two unknown modes. No reference value is
provided, and the repeated-root branch is treated separately. -/
namespace ATK.ParametricCore
namespace TwoMode

section Algebra
variable {K : Type*} [CommRing K]
def powerSum (a b : K) (n : ℕ) : K := a^n+b^n

theorem pair_roots (a b x : K) :
    x^2-(a+b)*x+a*b=(x-a)*(x-b) := by ring

theorem all_power_recurrence (a b : K) (n : ℕ) :
    powerSum a b (n+2)=(a+b)*powerSum a b (n+1)-a*b*powerSum a b n := by
  unfold powerSum
  simp only [pow_add]
  ring

theorem powers_two_to_four (a b : K) :
    powerSum a b 2=(a+b)^2-2*a*b ∧
    powerSum a b 3=(a+b)^3-3*a*b*(a+b) ∧
    powerSum a b 4=(a+b)^4-4*(a*b)*(a+b)^2+2*(a*b)^2 := by
  unfold powerSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem signed_powers (a b : K) :
    a^2-b^2=(a+b)*(a-b) ∧
    a^3-b^3=(a-b)*((a+b)^2-a*b) := by
  constructor <;> ring
end Algebra

open MeasureTheory Set

noncomputable def mode (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a^n*Real.exp (a*t)+b^n*Real.exp (b*t)

theorem single_derivative (a t : ℝ) :
    HasDerivAt (fun t => Real.exp (a*t)) (a*Real.exp (a*t)) t := by
  have h := (Real.hasDerivAt_exp (a*t)).comp t ((hasDerivAt_id t).const_mul a)
  simpa [Function.comp_def,mul_comm] using h

theorem mode_derivative (a b t : ℝ) (n : ℕ) :
    HasDerivAt (mode a b n) (mode a b (n+1) t) t := by
  unfold mode
  have h := ((single_derivative a t).const_mul (a^n)).add ((single_derivative b t).const_mul (b^n))
  convert h using 1 <;> simp only [pow_succ] <;> ring

theorem mode_recurrence (a b t : ℝ) (n : ℕ) :
    mode a b (n+2) t=(a+b)*mode a b (n+1) t-a*b*mode a b n t := by
  unfold mode
  simp only [pow_add]
  ring

noncomputable def W (a b t : ℝ) : ℝ :=
  mode a b 0 t * mode a b 2 t - (mode a b 1 t)^2

theorem W_exact (a b t : ℝ) : W a b t=(a-b)^2*Real.exp ((a+b)*t) := by
  have h : Real.exp (a*t)*Real.exp (b*t)=Real.exp ((a+b)*t) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [←h]
  unfold W mode
  norm_num
  ring

theorem W_nonzero_iff (a b t : ℝ) : W a b t≠0 ↔ a≠b := by
  rw [W_exact]
  constructor
  · intro h he
    apply h
    rw [he,sub_self,zero_pow (by decide),zero_mul]
  · intro h
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h)) (Real.exp_pos _).ne'

theorem numerator_sum (a b t : ℝ) :
    mode a b 0 t * mode a b 3 t - mode a b 1 t * mode a b 2 t=(a+b)*W a b t := by
  unfold W mode
  norm_num
  ring

theorem numerator_product (a b t : ℝ) :
    mode a b 1 t * mode a b 3 t - (mode a b 2 t)^2=a*b*W a b t := by
  unfold W mode
  norm_num
  ring

/-- The differential ratios recover the true sum and product independently
of the time at which the exact mode data are supplied. -/
theorem recover_sum_product (a b t : ℝ) (hne : a≠b) :
    (mode a b 0 t*mode a b 3 t-mode a b 1 t*mode a b 2 t)/W a b t=a+b ∧
    (mode a b 1 t*mode a b 3 t-(mode a b 2 t)^2)/W a b t=a*b := by
  rw [numerator_sum,numerator_product]
  have hw := (W_nonzero_iff a b t).mpr hne
  constructor <;> field_simp [hw]

/-- The repeated-root branch has a different producer, not a fabricated
value for a 0/0 ratio. -/
theorem repeated_mode_recovery (a t : ℝ) :
    W a a t=0 ∧ mode a a 1 t/mode a a 0 t=a := by
  constructor
  · simp [W_exact]
  · unfold mode
    norm_num
    have hd : Real.exp (a*t)+Real.exp (a*t)≠0 := by positivity
    field_simp [hd]

noncomputable def primitive (a t : ℝ) : ℝ :=
  if a=0 then t else Real.exp (a*t)/a

theorem primitive_derivative (a t : ℝ) :
    HasDerivAt (primitive a) (Real.exp (a*t)) t := by
  by_cases ha : a=0
  · subst a
    have he : primitive 0 = (fun y => y) := by funext y; simp [primitive]
    rw [he]
    change HasDerivAt id (Real.exp (0*t)) t
    rw [zero_mul, Real.exp_zero]
    exact hasDerivAt_id t
  · have h := (single_derivative a t).div_const a
    have hd : a*Real.exp (a*t)/a=Real.exp (a*t) := by field_simp [ha]
    rw [hd] at h
    have he : primitive a = (fun y => Real.exp (a*y)/a) := by funext y; simp [primitive,ha]
    rw [he]
    exact h

theorem mode_continuous (a b : ℝ) (n : ℕ) : Continuous (mode a b n) := by
  unfold mode
  fun_prop

/-- Every endpoint is a free variable. Exact branch for a=0 or b=0. -/
theorem mode_integral (a b u v : ℝ) :
    (∫ t in u..v, mode a b 0 t)=
      (primitive a v-primitive a u)+(primitive b v-primitive b u) := by
  have hd : ∀ t, HasDerivAt (fun t => primitive a t+primitive b t) (mode a b 0 t) t := by
    intro t
    change HasDerivAt (primitive a+primitive b) (mode a b 0 t) t
    simpa [mode] using (primitive_derivative a t).add (primitive_derivative b t)
  have he : deriv (fun t => primitive a t+primitive b t)=mode a b 0 :=
    funext fun t => (hd t).deriv
  have hi := intervalIntegral.integral_deriv_eq_sub (a:=u) (b:=v)
    (fun t _ => (hd t).differentiableAt)
    (by rw [he]; exact (mode_continuous a b 0).intervalIntegrable u v)
  rw [he] at hi
  linarith only [hi]

theorem mode_integral_derivative (a b u v : ℝ) (n : ℕ) :
    (∫ t in u..v, mode a b (n+1) t)=mode a b n v-mode a b n u := by
  have he : deriv (mode a b n)=mode a b (n+1) := funext fun t => (mode_derivative a b t n).deriv
  rw [←he]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (mode_derivative a b t n).differentiableAt)
    (by rw [he]; exact (mode_continuous a b (n+1)).intervalIntegrable u v)

/-- Integral form of the ODE with free limits and preserved boundary states. -/
theorem integrated_mode_equation (a b u v : ℝ) :
    mode a b 1 v-mode a b 1 u-(a+b)*(mode a b 0 v-mode a b 0 u)+
      a*b*(∫ t in u..v, mode a b 0 t)=0 := by
  have h : (∫ t in u..v,mode a b 2 t)=
      ∫ t in u..v,(a+b)*mode a b 1 t-a*b*mode a b 0 t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact mode_recurrence a b t 0
  rw [intervalIntegral.integral_sub
    (((mode_continuous a b 1).const_mul (a+b)).intervalIntegrable u v)
    (((mode_continuous a b 0).const_mul (a*b)).intervalIntegrable u v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mode_integral_derivative a b u v 1,mode_integral_derivative a b u v 0] at h
  linarith only [h]

#print axioms pair_roots
#print axioms all_power_recurrence
#print axioms powers_two_to_four
#print axioms signed_powers
#print axioms single_derivative
#print axioms mode_derivative
#print axioms mode_recurrence
#print axioms W_exact
#print axioms W_nonzero_iff
#print axioms numerator_sum
#print axioms numerator_product
#print axioms recover_sum_product
#print axioms repeated_mode_recovery
#print axioms primitive_derivative
#print axioms mode_continuous
#print axioms mode_integral
#print axioms mode_integral_derivative
#print axioms integrated_mode_equation
end TwoMode
end ATK.ParametricCore
