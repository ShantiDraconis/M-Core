import ATK.N6CenteredProduct

open Polynomial Complex Filter Topology
open scoped BigOperators
namespace ATK.N6CenteredProduct

variable {ι : Type*}

/-- Same expression as the historical Canonico.E1; kept independent of ATK
so the delta can be replayed with only cached Mathlib. -/
noncomputable def genusOne (z : ℂ) : ℂ := (1 - z) * cexp z

theorem normalized_factor {ρ c d : ℂ} (hρ : ρ ≠ 0) (hc : ρ ≠ c)
    (hd : d ≠ 0) (z : ℂ) :
    genusOne ((c + d*z)/ρ) =
      genusOne (c/ρ) * (1 - ((ρ-c)/d)⁻¹*z) * cexp (d*z/ρ) := by
  have hlin : 1 - (c+d*z)/ρ = (1-c/ρ) * (1-((ρ-c)/d)⁻¹*z) := by
    have hsub : ρ - c ≠ 0 := sub_ne_zero.mpr hc
    rw [inv_div]
    field_simp
    ring
  unfold genusOne
  rw [add_div, Complex.exp_add]
  rw [← add_div, hlin]
  ring

theorem normalized_product (s : Finset ι) (ρ : ι → ℂ) (c d : ℂ)
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hc : ∀ i ∈ s, ρ i ≠ c)
    (hd : d ≠ 0) (z : ℂ) :
    (∏ i ∈ s, genusOne ((c + d*z)/ρ i)) =
       (∏ i ∈ s, genusOne (c/ρ i)) *
       (cprod s (fun i => (ρ i-c)/d)).eval z *
       cexp ((d*z) * ∑ i ∈ s, (ρ i)⁻¹) := by
  calc
    _ = ∏ i ∈ s, (genusOne (c/ρ i) * (1 - ((ρ i-c)/d)⁻¹*z)) *
      cexp (d*z/ρ i) := Finset.prod_congr rfl fun i hi => normalized_factor (hρ i hi) (hc i hi) hd z
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, cprod_eval, Finset.mul_sum, Complex.exp_sum]
      simp only [div_eq_mul_inv]

/-- Symmetric partial sums of reciprocals are equal to partial sums of a
quadratically decaying term. Unlike absolute summability of 1/ρ, this is
compatible with the actual zero counting law. -/
theorem reflected_reciprocal_sum (s : Finset ι) (ρ : ι → ℂ) (c : ℂ)
    (e : ι ≃ ι) (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (href : ∀ i, ρ (e i) = 2*c - ρ i)
    (hρ : ∀ i ∈ s, ρ i ≠ 0) :
    (∑ i ∈ s, (ρ i)⁻¹) = c * ∑ i ∈ s, (ρ i * ρ (e i))⁻¹ := by
  have hsum : ∑ i ∈ s, (ρ (e i))⁻¹ = ∑ i ∈ s, (ρ i)⁻¹ :=
    Finset.sum_equiv e hs fun _ _ => rfl
  have hpair : ∀ i ∈ s, (ρ i)⁻¹ + (ρ (e i))⁻¹ = 2 * (c * (ρ i * ρ (e i))⁻¹) := by
    intro i hi
    have ha := hρ i hi
    have hb := hρ (e i) ((hs i).mp hi)
    rw [mul_inv_rev]
    field_simp
    rw [href i]
    ring
  have h := Finset.sum_congr rfl hpair
  rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linear_combination h / 2

theorem reflected_reciprocal_summable (ρ : ι → ℂ) (e : ι ≃ ι)
    (h : Summable (fun i => ‖ρ i‖⁻¹ ^ 2)) :
    Summable (fun i => (ρ i * ρ (e i))⁻¹) := by
  have he : Summable (fun i => ‖ρ (e i)‖⁻¹ ^ 2) := h.comp_injective e.injective
  apply Summable.of_norm_bounded _ ((h.add he).div_const 2)
  intro i
  rw [norm_inv, norm_mul, mul_inv_rev]
  nlinarith [sq_nonneg (‖ρ i‖⁻¹ - ‖ρ (e i)‖⁻¹)]

/-- The reflected sums converge for every cofinal family of invariant finite
sets, not just a chosen enumeration of quartet representatives. -/
theorem reflected_reciprocal_tendsto (ρ : ι → ℂ) (c : ℂ) (e : ι ≃ ι)
    (S : ℕ → Finset ι) (hS : Tendsto S atTop atTop)
    (hs : ∀ N i, i ∈ S N ↔ e i ∈ S N)
    (href : ∀ i, ρ (e i) = 2*c - ρ i)
    (hρ : ∀ i, ρ i ≠ 0)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2)) :
    Tendsto (fun N => ∑ i ∈ S N, (ρ i)⁻¹) atTop
      (𝓝 (c * ∑' i, (ρ i * ρ (e i))⁻¹)) := by
  have h := (reflected_reciprocal_summable ρ e hsum).hasSum
  have H : Tendsto (fun F : Finset ι => ∑ i ∈ F, (ρ i * ρ (e i))⁻¹) atTop
      (𝓝 (∑' i, (ρ i * ρ (e i))⁻¹)) := h
  refine ((H.comp hS).const_mul c).congr ?_
  intro N
  exact (reflected_reciprocal_sum (S N) ρ c e (hs N) href (fun i _ => hρ i)).symm

/-- Parity and a nonzero central value force the linear exponential factor to
vanish. It does not assume real zeros. -/
theorem even_exponential_coefficient_zero (F Q : ℂ → ℂ) (b : ℂ)
    (hF : ContinuousAt F 0) (h0 : F 0 ≠ 0)
    (hFe : ∀ z, F (-z) = F z) (hQe : ∀ z, Q (-z) = Q z)
    (hrep : ∀ z, F z = Q z * cexp (b*z)) : b = 0 := by
  have hev : ∀ᶠ z : ℂ in 𝓝 0, F z ≠ 0 := hF.eventually_ne h0
  have heq : (fun z : ℂ => cexp (b*z)) =ᶠ[𝓝 0] (fun z => cexp ((-b)*z)) := by
    filter_upwards [hev] with z hz
    have hq : Q z ≠ 0 := by
      intro h
      apply hz
      rw [hrep, h, zero_mul]
    have h := hFe z
    rw [hrep (-z), hrep z, hQe z] at h
    have he := mul_left_cancel₀ hq h.symm
    simpa only [mul_neg, neg_mul] using he
  have hp : HasDerivAt (fun z : ℂ => cexp (b*z)) b 0 := by
    convert (Complex.hasDerivAt_exp (b*0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul b) using 1 <;> simp
  have hn : HasDerivAt (fun z : ℂ => cexp ((-b)*z)) (-b) 0 := by
    convert (Complex.hasDerivAt_exp ((-b)*0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (-b)) using 1 <;> simp
  have hb : b = -b := (hp.congr_of_eventuallyEq heq.symm).unique hn
  linear_combination hb / 2

end ATK.N6CenteredProduct

#print axioms ATK.N6CenteredProduct.normalized_factor
#print axioms ATK.N6CenteredProduct.normalized_product
#print axioms ATK.N6CenteredProduct.reflected_reciprocal_sum
#print axioms ATK.N6CenteredProduct.reflected_reciprocal_summable
#print axioms ATK.N6CenteredProduct.reflected_reciprocal_tendsto
#print axioms ATK.N6CenteredProduct.even_exponential_coefficient_zero
