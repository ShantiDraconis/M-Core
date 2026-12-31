import ATK.NSEnergia

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped Real

namespace ATK.NSEnergyIdentity44
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSMild ATK.NSSuave ATK.NSTempo
  ATK.NSSimetria ATK.NSFisico ATK.NSEnergia

variable {ν T : ℝ} {a₀ : E3 → C3} {a : ℝ → E3 → C3}

/-- Pointwise rate preserves the entire dissipative term, not just its sign. -/
theorem rate_pointwise (hdivF : ∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0)
    (s : ℝ) (ξ : E3) :
    2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re =
      -2 * kappa ν ξ * ‖a s ξ‖^2 -
      2 * (inner ℂ (a s ξ) (Nl (a s) (a s) ξ)).re := by
  rw [ader_one, inner_sub_right, inner_lp_of_div (hdivF s ξ), inner_smul_right]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, RCLike.re_to_complex]
  ring

/-- Exact dissipative equality at each time, using the actual historical trilinear cancellation. -/
theorem integral_rate_exact (ha : BoaW a) (hherm : ∀ t, Herm (a t))
    (hdivF : ∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0) (s : ℝ) :
    ∫ ξ, 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re =
      ∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2 := by
  obtain ⟨A,hA0,hA⟩ := ha.bound 5
  have hI1 : Integrable fun ξ => 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re :=
    (BoaW.integrable_inner ha (boaW_ader (ν := ν) ha 1) s).re.const_mul 2
  have hI0 := BoaW.integrable_inner ha (ha.nl ha) s
  have hI2 : Integrable fun ξ => 2 * (inner ℂ (a s ξ) (Nl (a s) (a s) ξ)).re :=
    hI0.re.const_mul 2
  have hID : Integrable fun ξ => -2 * kappa ν ξ * ‖a s ξ‖^2 := by
    refine (hI1.add hI2).congr (Eventually.of_forall fun ξ => ?_)
    change 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re + 2 * (inner ℂ (a s ξ) (Nl (a s) (a s) ξ)).re = -2 * kappa ν ξ * ‖a s ξ‖^2
    rw [rate_pointwise hdivF]
    ring
  calc
    _ = ∫ ξ, (-2 * kappa ν ξ * ‖a s ξ‖^2 -
        2 * (inner ℂ (a s ξ) (Nl (a s) (a s) ξ)).re) :=
      integral_congr_ae (Eventually.of_forall (rate_pointwise hdivF s))
    _ = (∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2) -
        ∫ ξ, 2 * (inner ℂ (a s ξ) (Nl (a s) (a s) ξ)).re :=
      integral_sub hID hI2
    _ = _ := by
      rw [integral_const_mul]
      change (∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2) - 2 * (∫ ξ, RCLike.re (inner ℂ (a s ξ) (Nl (a s) (a s) ξ))) = _
      rw [integral_re hI0,
        integral_inner_Nl_self (ha.cont_s s) (hherm s) (hdivF s) hA0 (hA s)]
      simp

/-- Exact time-integrated energy law for the original smooth local mild amplitude. -/
theorem energy_identity (ha : BoaW a)
    (hmild : ∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • a₀ ξ -
      ∫ s in (0:ℝ)..t, duhI ν a a t s ξ)
    (hherm : ∀ t, Herm (a t)) (hdivF : ∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ ξ, ‖a t ξ‖^2) - (∫ ξ, ‖a 0 ξ‖^2) =
      ∫ s in (0:ℝ)..t, ∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2 := by
  set h : ℝ → E3 → ℝ := fun s ξ => 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re with hh
  obtain ⟨C,hC0,hC⟩ := BoaW.inner_bound ha (boaW_ader (ν := ν) ha 1)
  have hint : Integrable (Function.uncurry h) ((volume.restrict (uIoc 0 t)).prod volume) := by
    have h1 : Integrable (fun _ : ℝ => 2 * C) (volume.restrict (uIoc 0 t)) :=
      integrableOn_const (by simp [uIoc])
    have hdom : Integrable (fun p : ℝ × E3 => (2 * C) * (w 4 p.2)⁻¹)
        ((volume.restrict (uIoc 0 t)).prod volume) := h1.mul_prod integrable_w_inv
    have hcont : Continuous (Function.uncurry h) := by
      have c1 := ha.cont
      have c2 := (boaW_ader (ν := ν) ha 1).cont
      simp only [hh, Function.uncurry]
      fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖2 * (inner ℂ (a p.1 p.2) (ader ν a 1 p.1 p.2)).re‖ ≤ 2 * C * (w 4 p.2)⁻¹
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos two_pos]
    have := hC p.1 p.2
    have hre := Complex.abs_re_le_norm (inner ℂ (a p.1 p.2) (ader ν a 1 p.1 p.2))
    nlinarith
  calc
    _ = ∫ s in (0:ℝ)..t, ∫ ξ, h s ξ := by
      rw [← integral_sub (BoaW.integrable_norm_sq ha t) (BoaW.integrable_norm_sq ha 0),
        intervalIntegral_integral_swap hint]
      exact integral_congr_ae (Eventually.of_forall fun ξ => norm_sq_sub_eq ha hmild ξ ht)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact integral_rate_exact ha hherm hdivF s

end ATK.NSEnergyIdentity44

#print axioms ATK.NSEnergyIdentity44.rate_pointwise
#print axioms ATK.NSEnergyIdentity44.integral_rate_exact
#print axioms ATK.NSEnergyIdentity44.energy_identity
