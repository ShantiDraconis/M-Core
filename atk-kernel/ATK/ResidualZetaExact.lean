import ATK.FractionalMellinHistorical
open scoped BigOperators FourierTransform
open MeasureTheory Set Complex Filter Topology Asymptotics
namespace MCore.RH.R0

theorem rhoRepresentativeC_mellinConvergent
    (n : ℕ) (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (rhoRepresentativeC n) s := by
  have hm : Measurable (rhoRepresentativeC n) := by
    unfold rhoRepresentativeC rhoRepresentative rhoBase
    exact (measurable_const.div (measurable_const.mul measurable_id)).fract.complex_ofReal
  have hl : LocallyIntegrableOn (rhoRepresentativeC n) (Ioi 0) := by
    refine (locallyIntegrableOn_const (s := Ioi (0 : ℝ)) (1 : ℂ)).mono_enorm hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [enorm_le_iff_norm_le]
    simpa using rhoC_norm_le_one n x
  have hinf : rhoRepresentativeC n =O[atTop] (fun x : ℝ => x ^ (-1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg_one, norm_inv, Real.norm_of_nonneg hx.le, one_mul]
    simpa [one_div] using rhoC_norm_le_inv n hx
  have hz : rhoRepresentativeC n =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (0 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with x
    simpa using rhoC_norm_le_one n x
  exact mellinConvergent_of_isBigO_rpow (a := 1) (b := 0) hl hinf hs1 (by simpa only [neg_zero] using hz) hs0

theorem chiRepresentativeC_mellinConvergent
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent chiRepresentativeC s := by
  have hm : Measurable chiRepresentativeC := by
    unfold chiRepresentativeC chiRepresentative
    exact (Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const).complex_ofReal
  have hl : LocallyIntegrableOn chiRepresentativeC (Ioi 0) := by
    refine (locallyIntegrableOn_const (s := Ioi (0 : ℝ)) (1 : ℂ)).mono_enorm hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [enorm_le_iff_norm_le]
    simpa using chiC_norm_le_one x
  have hinf : chiRepresentativeC =O[atTop] (fun x : ℝ => x ^ (-1 : ℝ)) := by
    apply EventuallyEq.trans_isBigO
      (show chiRepresentativeC =ᶠ[atTop] (fun _ : ℝ => (0 : ℂ)) from ?_)
      (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact chiC_zero_of_one_le hx
  have hz : chiRepresentativeC =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (0 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with x
    simpa using chiC_norm_le_one x
  exact mellinConvergent_of_isBigO_rpow (a := 1) (b := 0) hl hinf hs1 (by simpa only [neg_zero] using hz) hs0

theorem mellin_chiRepresentativeC (s : ℂ) (hs0 : 0 < s.re) :
    mellin chiRepresentativeC s = 1 / s := by
  have hstd := (hasMellin_one_Ioc (s := s) hs0).2
  rw [← hstd]
  unfold mellin
  apply integral_congr_ae
  have h1 : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi 0)), x ≠ 1 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi,h1] with x hx hx1
  have hx0 : 0 < x := hx
  by_cases hxlt : x < 1
  · have hm : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0,hxlt.le⟩
    simp [chiRepresentativeC,chiRepresentative,hx0,hxlt,indicator_of_mem hm]
  · have hm : x ∉ Ioc (0 : ℝ) 1 := by intro h; exact hx1 (le_antisymm h.2 (not_lt.mp hxlt))
    simp [chiRepresentativeC,chiRepresentative,hx0,hxlt,indicator_of_notMem hm]

end MCore.RH.R0

open scoped BigOperators

namespace MCore.RH.R0

open MeasureTheory Set Complex

/-- Complex finite combination of the concrete Nyman--Beurling generators. -/
noncomputable def complexFiniteCombination
    {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x

/-- Dirichlet polynomial attached to the same coefficient vector. -/
noncomputable def concreteDirichletPolynomial
    {N : ℕ} (c : Fin N → ℝ) (s : ℂ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * (((rhoIndex i : ℕ) : ℂ) ^ (-s))

/-- Complex residual representative chi - sum c_i rho_i. -/
noncomputable def complexResidual
    {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  chiRepresentativeC x - complexFiniteCombination c x

/-- Finite Mellin sum, proved by induction with no exchange of infinite sums. -/
theorem hasMellin_complexFiniteCombination
    {N : ℕ} (c : Fin N → ℝ) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (complexFiniteCombination c) s
      (∑ i : Fin N, (c i : ℂ) * mellin (rhoRepresentativeC i) s) := by
  classical
  have hfin : ∀ S : Finset (Fin N),
      HasMellin
        (fun x : ℝ => ∑ i ∈ S, (c i : ℂ) * rhoRepresentativeC i x)
        s
        (∑ i ∈ S, (c i : ℂ) * mellin (rhoRepresentativeC i) s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        constructor
        · unfold MellinConvergent
          simp
        · simp [mellin]
    | @insert a S ha ih =>
        have hterm :
            MellinConvergent
              (fun x : ℝ => (c a : ℂ) * rhoRepresentativeC a x) s := by
          simpa [smul_eq_mul] using
            (rhoRepresentativeC_mellinConvergent a s hs0 hs1).const_smul (c a : ℂ)
        have hadd := hasMellin_add hterm ih.1
        constructor
        · simpa [Finset.sum_insert ha, mul_add, add_mul] using hadd.1
        · simp only [Finset.sum_insert ha]
          rw [hadd.2, ih.2]
          congr 1
          simpa [smul_eq_mul] using (hasMellin_const_smul (rhoRepresentativeC_mellinConvergent a s hs0 hs1) (c a : ℂ)).2
  unfold complexFiniteCombination
  exact hfin Finset.univ

/-- Mellin transform of the finite combination in zeta/Dirichlet-polynomial form. -/
theorem mellin_complexFiniteCombination
    {N : ℕ} (c : Fin N → ℝ) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (complexFiniteCombination c) s =
      - riemannZeta s / s * concreteDirichletPolynomial c s := by
  have h := (hasMellin_complexFiniteCombination c s hs0 hs1).2
  rw [h]
  simp_rw [mellin_rho_realized _ s hs0 hs1]
  unfold concreteDirichletPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Mellin convergence of the finite combination on the critical strip. -/
theorem complexFiniteCombination_mellinConvergent
    {N : ℕ} (c : Fin N → ℝ) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (complexFiniteCombination c) s :=
  (hasMellin_complexFiniteCombination c s hs0 hs1).1

/-- D3 algebraic core: exact Mellin transform of the residual. -/
theorem mellin_complexResidual
    {N : ℕ} (c : Fin N → ℝ) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (complexResidual c) s =
      (1 + riemannZeta s * concreteDirichletPolynomial c s) / s := by
  have hchi := chiRepresentativeC_mellinConvergent s hs0 hs1
  have hcomb := complexFiniteCombination_mellinConvergent c s hs0 hs1
  have hsub := hasMellin_sub hchi hcomb
  have hformula := hsub.2
  change mellin (complexResidual c) s = _
  rw [show complexResidual c =
      (fun x : ℝ => chiRepresentativeC x - complexFiniteCombination c x) by rfl]
  rw [hformula]
  rw [mellin_chiRepresentativeC s hs0]
  rw [mellin_complexFiniteCombination c s hs0 hs1]
  have hsne : s ≠ 0 := ne_zero_of_re_pos hs0
  field_simp [hsne]
  ring


end MCore.RH.R0

namespace MCore.RH.R0
open MeasureTheory Set Complex
theorem residual_mellin_norm_sq
    {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    ‖mellin (complexResidual c) ((1 / 2 : ℝ) + t * I)‖ ^ 2 =
      Complex.normSq
        (1 + riemannZeta ((1 / 2 : ℝ) + t * I) *
          concreteDirichletPolynomial c ((1 / 2 : ℝ) + t * I)) /
        ((1 / 4 : ℝ) + t ^ 2) := by
  have hs0 : 0 < (((1 / 2 : ℝ) + t * I : ℂ).re) := by norm_num
  have hs1 : (((1 / 2 : ℝ) + t * I : ℂ).re) < 1 := by norm_num
  rw [mellin_complexResidual c _ hs0 hs1]
  rw [norm_div, div_pow, Complex.sq_norm]
  have hden : ‖((1 / 2 : ℝ) + t * I : ℂ)‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq, pow_two]
    ring
  rw [hden]
theorem residual_mellin_plancherel_unconditional
    {N : ℕ} (c : Fin N → ℝ) :
    (∫ x : ℝ in Ioi 0, ‖complexResidual c x‖ ^ 2) =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ,
          Complex.normSq
            (1 + riemannZeta ((1 / 2 : ℝ) + t * I) *
              concreteDirichletPolynomial c ((1 / 2 : ℝ) + t * I)) /
            ((1 / 4 : ℝ) + t ^ 2) := by
  have hres : complexResidual c = residualRepresentativeC c := rfl
  rw [hres,residual_mellin_energy]
  rw [← hres]
  simp only [one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have he : (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℂ) := by norm_num
  rw [he]
  convert residual_mellin_norm_sq c t using 1 <;> norm_num <;> ring
#print axioms rhoRepresentativeC_mellinConvergent
#print axioms mellin_chiRepresentativeC
#print axioms mellin_complexResidual
#print axioms residual_mellin_plancherel_unconditional
end MCore.RH.R0

