import ATK.ParametricCore
import ATK.ParametricDifferentialIntegral
import ATK.ParametricAlgebraicCandidates

/-! Free reflection center, complex input, and free height.
No original reference center is inserted in the extraction. -/
namespace ATK.ParametricCore
namespace ReflectionExtraction
open MeasureTheory Set

def point (F : ℂ) (t : ℝ) : ℂ := ⟨F.re,F.im+t⟩

def reflect (F : ℂ) (h t : ℝ) : ℂ := (h:ℂ)-point F t

theorem product_re (F : ℂ) (h t : ℝ) :
    (point F t*reflect F h t).re=F.re*(h-F.re)+(F.im+t)^2 := by
  simp only [point,reflect,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem product_im (F : ℂ) (h t : ℝ) :
    (point F t*reflect F h t).im=(F.im+t)*(h-2*F.re) := by
  simp only [point,reflect,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Both branches retained. Even when t ≠ 0, a complex initial F can have
zero effective height. -/
theorem neutral_iff (F : ℂ) (h t : ℝ) :
    (point F t*reflect F h t).im=0 ↔ t= -F.im ∨ h=2*F.re := by
  rw [product_im,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (he|he)
    · exact Or.inl (by linarith)
    · exact Or.inr he
  · rintro (he|he)
    · exact Or.inl (by linarith)
    · exact Or.inr he

theorem center_unique_of_nonzero_height (F : ℂ) (h t : ℝ) (ht : F.im+t≠0) :
    (point F t*reflect F h t).im=0 ↔ h=2*F.re := by
  rw [product_im,mul_eq_zero,or_iff_right ht,sub_eq_zero]

noncomputable def neutralProduct (sigma tau t : ℝ) : ℝ :=
  sigma^2+(tau+t)^2

theorem neutral_real_product (F : ℂ) (h t : ℝ) (he : h=2*F.re) :
    (point F t*reflect F h t).re=neutralProduct F.re F.im t := by
  rw [product_re,he,neutralProduct]
  ring

theorem neutralProduct_derivative (sigma tau t : ℝ) :
    HasDerivAt (neutralProduct sigma tau) (2*(tau+t)) t := by
  unfold neutralProduct
  have hd := (((hasDerivAt_id t).const_add tau).pow 2).const_add (sigma^2)
  convert hd using 1 <;> simp [add_comm,mul_comm]

theorem neutralProduct_second_derivative (sigma tau t : ℝ) :
    HasDerivAt (deriv (neutralProduct sigma tau)) 2 t := by
  have he : deriv (neutralProduct sigma tau)=fun t => 2*(tau+t) :=
    funext fun t => (neutralProduct_derivative sigma tau t).deriv
  rw [he]
  simpa using (((hasDerivAt_id t).const_add tau).const_mul (2:ℝ))

theorem differential_extract (sigma tau t : ℝ) :
    neutralProduct sigma tau t-(deriv (neutralProduct sigma tau) t)^2/4=sigma^2 := by
  rw [(neutralProduct_derivative sigma tau t).deriv]
  unfold neutralProduct
  ring

theorem effective_height_extract (sigma tau t : ℝ) :
    deriv (neutralProduct sigma tau) t / 2=tau+t := by
  rw [(neutralProduct_derivative sigma tau t).deriv]
  ring

theorem h_square_extract (F : ℂ) (h t : ℝ) (he : h=2*F.re) :
    h^2=4*neutralProduct F.re F.im t-
      (deriv (neutralProduct F.re F.im) t)^2 := by
  rw [he,(neutralProduct_derivative F.re F.im t).deriv,neutralProduct]
  ring

noncomputable def neutralPrimitive (sigma tau t : ℝ) : ℝ :=
  sigma^2*t+(tau+t)^3/3

theorem neutralPrimitive_derivative (sigma tau t : ℝ) :
    HasDerivAt (neutralPrimitive sigma tau) (neutralProduct sigma tau t) t := by
  unfold neutralPrimitive neutralProduct
  have h1 := (hasDerivAt_id t).const_mul (sigma^2)
  have h2 := (((hasDerivAt_id t).const_add tau).pow 3).div_const 3
  have h := h1.add h2
  convert h using 1
  · funext y
    simp [Pi.add_apply,Pi.pow_apply,id]
    <;> ring
  · simp [id]
    <;> ring

theorem neutralProduct_integral (sigma tau a b : ℝ) :
    (∫ t in a..b,neutralProduct sigma tau t)=
      sigma^2*(b-a)+((tau+b)^3-(tau+a)^3)/3 := by
  have he : deriv (neutralPrimitive sigma tau)=neutralProduct sigma tau :=
    funext fun t => (neutralPrimitive_derivative sigma tau t).deriv
  have hi : IntervalIntegrable (neutralProduct sigma tau) volume a b :=
    (by unfold neutralProduct; fun_prop : Continuous (neutralProduct sigma tau)).intervalIntegrable a b
  have h := intervalIntegral.integral_deriv_eq_sub (a:=a) (b:=b)
    (fun t _ => (neutralPrimitive_derivative sigma tau t).differentiableAt)
    (by rw [he]; exact hi)
  rw [he] at h
  unfold neutralPrimitive at h
  linarith only [h]

theorem integral_extract (sigma tau a b : ℝ) (hab : b≠a) :
    ((∫ t in a..b,neutralProduct sigma tau t)/(b-a))-
      ((tau+a)^2+(tau+a)*(tau+b)+(tau+b)^2)/3=sigma^2 := by
  rw [neutralProduct_integral]
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem differential_integral_same (sigma tau t a b : ℝ) (hab : b≠a) :
    neutralProduct sigma tau t-(deriv (neutralProduct sigma tau) t)^2/4 =
      ((∫ u in a..b,neutralProduct sigma tau u)/(b-a))-
        ((tau+a)^2+(tau+a)*(tau+b)+(tau+b)^2)/3 := by
  rw [differential_extract,integral_extract sigma tau a b hab]

/-- Non-identifiability: for every proposed center-compatible real
coordinate and every effective height, the imaginary equation holds.
It supplies no numerical height witness by itself. -/
theorem height_remains_free (F : ℂ) (t : ℝ) :
    (point F t*reflect F (2*F.re) t).im=0 := by
  rw [product_im,sub_self,mul_zero]

/-- Complex algebraic candidates have a separate effective-height branch.
Their real coordinate is computed from their own exact radical. -/
noncomputable def psi (sign : ℝ) : ℂ := ⟨1/2,sign*Real.sqrt 3/2⟩

theorem psi_neutral_iff (sign h t : ℝ) :
    (point (psi sign) t*reflect (psi sign) h t).im=0 ↔
      t= -(sign*Real.sqrt 3/2) ∨ h=1 := by
  rw [neutral_iff]
  simp [psi]

theorem center_from_imaginary_residual (F : ℂ) (h t : ℝ) (ht : F.im+t≠0) :
    h=(point F t*reflect F h t).im/(F.im+t)+2*F.re := by
  rw [product_im]
  field_simp [ht]
  ring

theorem height_from_imaginary_residual (F : ℂ) (h t : ℝ) (hc : h-2*F.re≠0) :
    t=(point F t*reflect F h t).im/(h-2*F.re)-F.im := by
  rw [product_im]
  field_simp [hc]
  ring

#print axioms center_from_imaginary_residual
#print axioms height_from_imaginary_residual

#print axioms product_re
#print axioms product_im
#print axioms neutral_iff
#print axioms center_unique_of_nonzero_height
#print axioms neutral_real_product
#print axioms neutralProduct_derivative
#print axioms neutralProduct_second_derivative
#print axioms differential_extract
#print axioms effective_height_extract
#print axioms h_square_extract
#print axioms neutralPrimitive_derivative
#print axioms neutralProduct_integral
#print axioms integral_extract
#print axioms differential_integral_same
#print axioms height_remains_free
#print axioms psi_neutral_iff
end ReflectionExtraction
end ATK.ParametricCore
