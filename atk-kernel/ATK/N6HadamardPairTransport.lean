import ATK.N6CenteredSummability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exact normalization at the centre of a genus-one Hadamard pair.
This is the algebraic transport needed to identify the orbit product with
the actual centered xi function. Grouping the full multiset and passing to
the limit are separate steps. -/
noncomputable section
open Complex
namespace ATK.N6HadamardPairTransport

def E1 (z : ℂ) : ℂ := (1-z)*Complex.exp z

theorem E1_ratio (ρ c s : ℂ) (hρ : ρ ≠ 0) (hcent : c ≠ ρ) :
    E1 (s/ρ) / E1 (c/ρ) =
      (1-(s-c)/(ρ-c))*Complex.exp ((s-c)/ρ) := by
  have hd : ρ-c ≠ 0 := sub_ne_zero.mpr hcent.symm
  have hden : 1-c/ρ ≠ 0 := by
    intro h
    apply hcent
    have h' : c/ρ=1 := (sub_eq_zero.mp h).symm
    exact (div_eq_iff hρ).mp h' |>.trans (one_mul _)
  have hr : (1-s/ρ)/(1-c/ρ) = 1-(s-c)/(ρ-c) := by
    field_simp [hρ,hd,hden] <;> ring
  unfold E1
  rw [mul_div_mul_comm,hr,← Complex.exp_sub]
  congr 1
  ring

theorem normalized_pair (ρ z : ℂ) (hρ : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hcent : ρ ≠ 1/2) :
    E1 ((1/2+z)/ρ)/E1 ((1/2)/ρ) *
    (E1 ((1/2+z)/(1-ρ))/E1 ((1/2)/(1-ρ))) =
      (1-(z/(ρ-1/2))^2) *
      Complex.exp (z*(ρ⁻¹+(1-ρ)⁻¹)) := by
  have h1 : (1-ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have hc : (1/2:ℂ) ≠ 1-ρ := by intro h; apply hcent; linear_combination h
  rw [E1_ratio ρ (1/2) (1/2+z) hρ hcent.symm]
  -- normalize the second ratio in the same centre
  rw [E1_ratio (1-ρ) (1/2) (1/2+z) h1 hc]
  have hz : (1/2:ℂ)+z-1/2=z := by ring
  rw [hz]
  have hd : (1-ρ)-(1/2:ℂ)=-(ρ-1/2) := by ring
  rw [hd,div_neg]
  have he : z/ρ+z/(1-ρ)=z*(ρ⁻¹+(1-ρ)⁻¹) := by ring
  rw [← he,Complex.exp_add]
  ring


theorem even_derivative_zero (f : ℂ → ℂ) (d : ℂ)
    (hd : HasDerivAt f d 0) (he : ∀ z, f (-z) = f z) : d=0 := by
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) 0 := by
    convert (hasDerivAt_id (0:ℂ)).neg using 1
    funext z; rfl
  have hd' : HasDerivAt f d (-(0:ℂ)) := by simpa only [neg_zero] using hd
  have h' := hd'.comp (0:ℂ) hneg
  have h'' : HasDerivAt f (-d) 0 := by
    convert h' using 1
    · funext z
      exact (he z).symm
    · ring
  have hEq := hd.unique h''
  linear_combination hEq / 2

/-- Once the centered Hadamard factorization has an even analytic product
with nonzero value at zero, the residual affine exponential has zero slope. -/
theorem even_factor_slope_zero (P F : ℂ → ℂ) (A B d : ℂ)
    (hP : HasDerivAt P d 0) (hP0 : P 0 ≠ 0)
    (hPe : ∀ z, P (-z)=P z) (hFe : ∀ z, F (-z)=F z)
    (hfact : ∀ z, F z = Complex.exp (A+B*z)*P z) :
    B=0 := by
  have hd : d=0 := even_derivative_zero P d hP hPe
  have hlin : HasDerivAt (fun z : ℂ => A+B*z) B 0 := by
    convert ((hasDerivAt_id (0:ℂ)).const_mul B).const_add A using 1 <;> simp
  have hex : HasDerivAt (fun z : ℂ => Complex.exp (A+B*z)) (Complex.exp A*B) 0 := by
    convert (Complex.hasDerivAt_exp (A+B*0)).comp 0 hlin using 1
    · funext z; rfl
    · simp
  have hp : HasDerivAt F ((Complex.exp A*B)*P 0) 0 := by
    have hp' := hex.mul hP
    rw [hd] at hp'
    convert hp' using 1
    · funext z
      exact hfact z
    · ring
  have hz := even_derivative_zero F _ hp hFe
  have hprod : Complex.exp A*B=0 := (mul_eq_zero.mp hz).resolve_right hP0
  exact (mul_eq_zero.mp hprod).resolve_left (Complex.exp_ne_zero A)

end ATK.N6HadamardPairTransport
#print axioms ATK.N6HadamardPairTransport.E1_ratio
#print axioms ATK.N6HadamardPairTransport.normalized_pair

#print axioms ATK.N6HadamardPairTransport.even_derivative_zero
#print axioms ATK.N6HadamardPairTransport.even_factor_slope_zero
