import ATK.WilsonFiniteDecay

namespace ATK.WilsonTransferPositive
open MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1200000
section Generic
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem L2_sq_integral (f : Lp ℂ 2 ν) :
    (∫ x, ‖f x‖ ^ 2 ∂ν) = ‖f‖ ^ 2 := by
  have h : inner ℂ f f = (‖f‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (∫ x, (‖f x‖ : ℂ)^2 ∂ν) = (‖f‖ : ℂ)^2 at h
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact_mod_cast h

theorem L2_norm_ae_eq_of_le {f g : Lp ℂ 2 ν}
    (hle : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖g x‖) (hn : ‖g‖ ≤ ‖f‖) :
    ∀ᵐ x ∂ν, ‖f x‖ = ‖g x‖ := by
  have hn' := le_antisymm (Lp.norm_le_norm_of_ae_le hle) hn
  have hf : Integrable (fun x => ‖f x‖ ^ 2) ν := (Lp.memLp f).integrable_norm_pow (by decide)
  have hg : Integrable (fun x => ‖g x‖ ^ 2) ν := (Lp.memLp g).integrable_norm_pow (by decide)
  have hsq : (fun x => ‖f x‖ ^ 2) ≤ᵐ[ν] (fun x => ‖g x‖ ^ 2) :=
    hle.mono fun x h => pow_le_pow_left₀ (norm_nonneg _) h 2
  have he := (integral_eq_iff_of_ae_le hf hg hsq).mp (by rw [L2_sq_integral,L2_sq_integral,hn'])
  exact he.mono fun x h => by nlinarith [norm_nonneg (f x), norm_nonneg (g x)]

noncomputable def modulusMem (f : Lp ℂ 2 ν) : MemLp (fun x => (‖f x‖ : ℂ)) 2 ν :=
  (Lp.memLp f).congr_norm
    ((Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])

noncomputable def L2_modulus (f : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (modulusMem f).toLp (fun x => (‖f x‖ : ℂ))

theorem L2_modulus_ae (f : Lp ℂ 2 ν) : L2_modulus f =ᵐ[ν] fun x => (‖f x‖ : ℂ) :=
  (modulusMem f).coeFn_toLp

theorem L2_modulus_norm (f : Lp ℂ 2 ν) : ‖L2_modulus f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂ν, ‖L2_modulus f x‖ = ‖f x‖ :=
    (L2_modulus_ae f).mono fun x h => by rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ h => h.le)) (Lp.norm_le_norm_of_ae_le (h.mono fun _ h => h.ge))

theorem positive_real_ae_of_norm (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂ν, L2_modulus f x = (‖f x‖ : ℂ) ∧ 0 ≤ (L2_modulus f x).re :=
  (L2_modulus_ae f).mono fun x h => ⟨h, by rw [h,Complex.ofReal_re]; positivity⟩

#print axioms L2_sq_integral
#print axioms L2_norm_ae_eq_of_le
#print axioms L2_modulus_ae
#print axioms L2_modulus_norm
#print axioms positive_real_ae_of_norm
end Generic
end ATK.WilsonTransferPositive
