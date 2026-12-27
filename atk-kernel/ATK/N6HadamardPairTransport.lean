import ATK.N6CenteredSummability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exact normalization at the centre of a genus-one Hadamard pair.
This is the algebraic transport needed to identify the orbit product with
the actual centered xi function. Grouping the full multiset and passing to
the limit are separate steps. -/
noncomputable section
open Complex Filter Topology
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


/-- Finite simultaneous normalisation: the exponent is the sum of pair
coefficients, while the other factor is an even polynomial in z. -/
theorem normalized_pairs_finset {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (z : ℂ)
    (hnz : ∀ i ∈ S, ρ i ≠ 0) (h1 : ∀ i ∈ S, ρ i ≠ 1)
    (hc : ∀ i ∈ S, ρ i ≠ 1/2) :
    (∏ i ∈ S, E1 ((1/2+z)/ρ i)/E1 ((1/2)/ρ i) *
      (E1 ((1/2+z)/(1-ρ i))/E1 ((1/2)/(1-ρ i)))) =
      (∏ i ∈ S, (1-(z/(ρ i-1/2))^2)) *
        Complex.exp (z*(∑ i ∈ S, ((ρ i)⁻¹+(1-ρ i)⁻¹))) := by
  calc
    _ = ∏ i ∈ S, (1-(z/(ρ i-1/2))^2) *
        Complex.exp (z*((ρ i)⁻¹+(1-ρ i)⁻¹)) := by
          exact Finset.prod_congr rfl fun i hi => normalized_pair (ρ i) z (hnz i hi) (h1 i hi) (hc i hi)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]


theorem pair_exponent_summable {ι : Type*} (ρ : ι → ℂ)
    (hnz : ∀ i, ρ i ≠ 0) (h1 : ∀ i, ρ i ≠ 1)
    (hsum : Summable (fun i => ‖(ρ i)⁻¹‖^2)) :
    Summable (fun i => (ρ i)⁻¹+(1-ρ i)⁻¹) := by
  have hshift := ATK.N6CenteredSummability.inverse_square_shift_summable ρ hnz hsum 1
  have href : Summable (fun i => ‖(1-ρ i)⁻¹‖^2) := by
    convert hshift using 1
    funext i
    rw [norm_inv,norm_inv,norm_sub_rev]
  apply ((hsum.add href).mul_left (1/2:ℝ)).of_norm_bounded
  intro i
  have hz : (1-ρ i : ℂ) ≠ 0 := sub_ne_zero.mpr (h1 i).symm
  have he : (ρ i)⁻¹+(1-ρ i)⁻¹ = (ρ i)⁻¹*(1-ρ i)⁻¹ := by
    field_simp [hnz i,hz] <;> ring
  rw [he,norm_mul]
  nlinarith [sq_nonneg (‖(ρ i)⁻¹‖-‖(1-ρ i)⁻¹‖)]


/-- Pass the finite identity to the symmetric, multiplicity-respecting pair
product whenever the normalized historical canonical product is known to
be this paired limit. No zero enumeration is assumed implicitly. -/
theorem paired_normalized_limit {ι : Type*} (ρ : ι → ℂ) (z F : ℂ)
    (hnz : ∀ i, ρ i ≠ 0) (h1 : ∀ i, ρ i ≠ 1)
    (hc : ∀ i, ρ i ≠ 1/2)
    (hsum : Summable (fun i => ‖(ρ i)⁻¹‖^2))
    (hNorm : Tendsto (fun S : Finset ι => ∏ i ∈ S,
      E1 ((1/2+z)/ρ i)/E1 ((1/2)/ρ i) *
      (E1 ((1/2+z)/(1-ρ i))/E1 ((1/2)/(1-ρ i)))) atTop (𝓝 F)) :
    F = (∏' i, (1-(z/(ρ i-1/2))^2)) *
      Complex.exp (z*(∑' i, ((ρ i)⁻¹+(1-ρ i)⁻¹))) := by
  have hshift := ATK.N6CenteredSummability.inverse_square_shift_summable ρ hnz hsum (1/2)
  have H : Summable (fun i => ‖-(z/(ρ i-1/2))^2‖) := by
    convert hshift.mul_left (‖z‖^2) using 1
    funext i
    simp only [norm_neg,norm_pow,norm_div,norm_inv,div_pow,div_eq_mul_inv,mul_pow,norm_mul]
  have hprod : Multipliable (fun i => 1-(z/(ρ i-1/2))^2) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable H
  have hsum' := pair_exponent_summable ρ hnz h1 hsum
  have hExp : Tendsto (fun S : Finset ι => Complex.exp (z*(∑ i ∈ S, ((ρ i)⁻¹+(1-ρ i)⁻¹))))
      atTop (𝓝 (Complex.exp (z*(∑' i, ((ρ i)⁻¹+(1-ρ i)⁻¹))))) :=
    (Complex.continuous_exp.continuousAt.tendsto.comp (hsum'.hasSum.const_mul z))
  have hProd : Tendsto (fun S : Finset ι => ∏ i ∈ S, (1-(z/(ρ i-1/2))^2)) atTop (𝓝 (∏' i, (1-(z/(ρ i-1/2))^2))) := hprod.hasProd
  apply tendsto_nhds_unique hNorm
  apply (hProd.mul hExp).congr
  intro S
  exact (normalized_pairs_finset S ρ z (fun i _ => hnz i) (fun i _ => h1 i) (fun i _ => hc i)).symm


/-- The limiting even product is automatically differentiable at the centre
once it has been identified up to a nonvanishing exponential with a
differentiable historical xi function; no extra analytic premise needed. -/
theorem even_factor_slope_of_F (P F : ℂ → ℂ) (A B : ℂ)
    (hF : DifferentiableAt ℂ F 0) (hP0 : P 0 ≠ 0)
    (hPe : ∀ z, P (-z)=P z) (hFe : ∀ z, F (-z)=F z)
    (hfact : ∀ z, F z = Complex.exp (A+B*z)*P z) :
    B=0 := by
  have hPident : P = fun z => Complex.exp (-(A+B*z))*F z := by
    funext z
    rw [hfact z,← mul_assoc,← Complex.exp_add]
    simp
  have hp : DifferentiableAt ℂ P 0 := by
    rw [hPident]
    apply DifferentiableAt.mul _ hF
    fun_prop
  exact even_factor_slope_zero P F A B _ hp.hasDerivAt hP0 hPe hFe hfact


/-- Centered identity: once the paired normalization limit has been linked
to the historical Hadamard product, evenness eliminates the residual
linear exponent. The remaining premise is the faithful paired-limit
identification (including zero multiplicities), not RH. -/
theorem centered_product_of_paired_limit {ι : Type*} (ρ : ι → ℂ)
    (F g : ℂ→ℂ) (A B : ℂ)
    (hnz : ∀ i, ρ i ≠ 0) (h1 : ∀ i, ρ i ≠ 1)
    (hc : ∀ i, ρ i ≠ 1/2)
    (hsum : Summable (fun i => ‖(ρ i)⁻¹‖^2))
    (hF : DifferentiableAt ℂ F 0) (hFe : ∀ z, F (-z)=F z)
    (hfact : ∀ z, F z = Complex.exp (A+B*z)*g z)
    (hNorm : ∀ z, Tendsto (fun S : Finset ι => ∏ i ∈ S,
      E1 ((1/2+z)/ρ i)/E1 ((1/2)/ρ i) *
      (E1 ((1/2+z)/(1-ρ i))/E1 ((1/2)/(1-ρ i)))) atTop (𝓝 (g z))) :
    ∀ z, F z = Complex.exp A*(∏' i, (1-(z/(ρ i-1/2))^2)) := by
  let P : ℂ→ℂ := fun z => ∏' i, (1-(z/(ρ i-1/2))^2)
  let C := ∑' i, ((ρ i)⁻¹+(1-ρ i)⁻¹)
  have hP0 : P 0 = 1 := by simp [P]
  have hPe : ∀ z, P (-z)=P z := by
    intro z
    unfold P
    congr 1
    funext i
    rw [neg_div,neg_sq]
  have hnew : ∀ z, F z = Complex.exp (A+(B+C)*z)*P z := by
    intro z
    rw [hfact z,paired_normalized_limit ρ z (g z) hnz h1 hc hsum (hNorm z)]
    change Complex.exp (A+B*z)*(P z*Complex.exp (z*C)) = _
    rw [mul_comm (P z),← mul_assoc,← Complex.exp_add]
    congr 2 <;> ring
  have hslope := even_factor_slope_of_F P F A (B+C) hF (by rw [hP0]; exact one_ne_zero) hPe hFe hnew
  intro z
  rw [hnew z,hslope,zero_mul,add_zero]

end ATK.N6HadamardPairTransport
#print axioms ATK.N6HadamardPairTransport.E1_ratio
#print axioms ATK.N6HadamardPairTransport.normalized_pair

#print axioms ATK.N6HadamardPairTransport.even_derivative_zero
#print axioms ATK.N6HadamardPairTransport.even_factor_slope_zero

#print axioms ATK.N6HadamardPairTransport.normalized_pairs_finset

#print axioms ATK.N6HadamardPairTransport.pair_exponent_summable

#print axioms ATK.N6HadamardPairTransport.paired_normalized_limit

#print axioms ATK.N6HadamardPairTransport.even_factor_slope_of_F

#print axioms ATK.N6HadamardPairTransport.centered_product_of_paired_limit
