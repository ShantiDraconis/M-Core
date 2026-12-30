import ATK.ParametricTwoMode

namespace ATK.ParametricCore
namespace TwoMode

section Algebra
variable {K : Type*} [CommRing K]
def powerDifference (a b : K) (n : ℕ) := a^n-b^n

theorem difference_recurrence (a b : K) (n : ℕ) :
    powerDifference a b (n+2)=(a+b)*powerDifference a b (n+1)-a*b*powerDifference a b n := by
  unfold powerDifference
  simp only [pow_add]
  ring

theorem initial_both (a b : K) :
    powerSum a b 0=2 ∧ powerSum a b 1=a+b ∧
    powerDifference a b 0=0 ∧ powerDifference a b 1=a-b := by
  simp [powerSum,powerDifference]
  ring

theorem difference_orders_2_6 (a b : K) :
    powerDifference a b 2=(a-b)*(a+b) ∧
    powerDifference a b 3=(a-b)*((a+b)^2-a*b) ∧
    powerDifference a b 4=(a-b)*((a+b)^3-2*(a+b)*(a*b)) ∧
    powerDifference a b 5=(a-b)*((a+b)^4-3*(a+b)^2*(a*b)+(a*b)^2) ∧
    powerDifference a b 6=(a-b)*((a+b)^5-4*(a+b)^3*(a*b)+3*(a+b)*(a*b)^2) := by
  unfold powerDifference
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem sum_orders_5_6 (a b : K) :
    powerSum a b 5=(a+b)^5-5*(a+b)^3*(a*b)+5*(a+b)*(a*b)^2 ∧
    powerSum a b 6=(a+b)^6-6*(a+b)^4*(a*b)+9*(a+b)^2*(a*b)^2-2*(a*b)^3 := by
  unfold powerSum
  constructor <;> ring

theorem orientation_square (a b : K) :
    (a-b)^2=2*powerSum a b 2-(powerSum a b 1)^2 := by
  unfold powerSum
  ring

/-- Intrinsic quadratic branch: no numerical golden-ratio value supplied. -/
theorem phi_power_family (p : K) (h : p^2=p+1) (n : ℕ) :
    powerSum (p+1) p n=p^(2*n)+p^n ∧
    powerDifference (p+1) p n=p^(2*n)-p^n := by
  unfold powerSum powerDifference
  rw [←h,pow_mul]
  exact ⟨rfl,rfl⟩

/-- Intrinsic complex branch: the relation alone forces period dividing six. -/
theorem psi_cube_six (p : K) (h : p^2-p+1=0) : p^3= -1 ∧ p^6=1 := by
  have h3 : p^3= -1 := by linear_combination (p+1)*h
  refine ⟨h3,?_⟩
  rw [show (6:ℕ)=3*2 by decide,pow_mul,h3]
  ring

theorem psi_branch_periodicity (p : K) (h : p^2-p+1=0) (n : ℕ) :
    powerSum (p-1) p (n+6)=powerSum (p-1) p n ∧
    powerDifference (p-1) p (n+6)=powerDifference (p-1) p n := by
  have hp := (psi_cube_six p h).2
  have ha : (p-1)^6=1 := by
    have he : p-1=p^2 := by linear_combination -h
    rw [he,←pow_mul,show (2*6:ℕ)=6*2 by decide,pow_mul,hp]
    ring
  unfold powerSum powerDifference
  simp [pow_add,hp,ha]

end Algebra

section Field
variable {K : Type*} [Field K] [CharZero K]

theorem recover_product_orientation (a b : K) :
    a*b=((powerSum a b 1)^2-powerSum a b 2)/2 ∧
    a=(powerSum a b 1+(a-b))/2 ∧
    b=(powerSum a b 1-(a-b))/2 := by
  unfold powerSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem ratio_recovered (a b : K) (hb : b≠0) :
    a/b=(powerSum a b 1+(a-b))/(powerSum a b 1-(a-b)) := by
  unfold powerSum
  simp only [pow_one]
  have hd : a+b-(a-b)≠0 := by
    have he : a+b-(a-b)=2*b := by ring
    rw [he]; exact mul_ne_zero (by norm_num) hb
  field_simp [hb,hd] <;> ring
end Field

/-- Independent evaluation of the same intrinsic relation using the
integral rather than the Wronskian. It is not an extra independent axiom. -/
theorem product_from_integral (a b t : ℝ)
    (hI : (∫ u in (0:ℝ)..t,mode a b 0 u)≠0) :
    a*b=((a+b)*(mode a b 0 t-1)-mode a b 1 t)/
      (∫ u in (0:ℝ)..t,mode a b 0 u) := by
  have h := integrated_mode_equation a b 0 t
  have h0 : mode a b 0 0=2 := by simp [mode]; ring
  have h1 : mode a b 1 0=a+b := by simp [mode]
  rw [h0,h1] at h
  apply (eq_div_iff hI).mpr
  nlinarith [h]

#print axioms difference_recurrence
#print axioms initial_both
#print axioms difference_orders_2_6
#print axioms sum_orders_5_6
#print axioms orientation_square
#print axioms phi_power_family
#print axioms psi_cube_six
#print axioms psi_branch_periodicity
#print axioms recover_product_orientation
#print axioms ratio_recovered
#print axioms product_from_integral
end TwoMode
end ATK.ParametricCore
