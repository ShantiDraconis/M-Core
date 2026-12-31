import ATK.WilsonConditionalInfluence20261231

/-! Sharper native Wilson action and conditional law bounds: ordered
diagonal plaquettes have holonomy 1 exactly, so their action contribution
cancels for every configuration. The estimate is independent of periodic
volume, including collisions of neighboring sites. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open Finset
open ATK.BaseWilsonMedida
variable {d L : ℕ} [NeZero L] {G : Type*} [Group G]

theorem site_perturbation_action_offdiag_bound (χ : G → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j) :
    |wilson χ U-wilson χ V| ≤ 6*K*(d:ℝ)*((d-1:ℕ):ℝ) := by
  classical
  let term (x : Sitio d L) (μ ν : Fin d) :=
    (1-χ (plaqueta U x μ ν))-(1-χ (plaqueta V x μ ν))
  have he : wilson χ U-wilson χ V =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, term x μ ν := by
    unfold wilson term
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.sum_comm]
  rw [he]
  have hb (μ ν : Fin d) :
      (∑ x : Sitio d L, |term x μ ν|) ≤ 6*K := by
    calc
      _ ≤ ∑ x : Sitio d L,
          ((if x=s then 2*K else 0) +
           (if x=s-e μ then 2*K else 0) +
           (if x=s-e ν then 2*K else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        have hB : |term x μ ν| ≤ 2*K := by
          have ht : term x μ ν = χ (plaqueta V x μ ν)-χ (plaqueta U x μ ν) := by
            unfold term
            ring
          rw [ht]
          exact (abs_sub _ _).trans (by linarith [hK (plaqueta V x μ ν),hK (plaqueta U x μ ν)])
        have hnonneg (y : Sitio d L) : 0 ≤ (if x=y then 2*K else 0) := by
          split <;> linarith
        by_cases hx : x=s
        · rw [if_pos hx]
          linarith [hnonneg (s-e μ),hnonneg (s-e ν)]
        · rw [if_neg hx]
          by_cases hμ : x=s-e μ
          · rw [if_pos hμ]
            linarith [hnonneg (s-e ν)]
          · rw [if_neg hμ]
            by_cases hν : x=s-e ν
            · rw [if_pos hν]
              linarith
            · rw [if_neg hν]
              have hp := plaquette_eq_of_site_perturbation U V s x μ ν h hx hμ hν
              dsimp [term]
              rw [hp]
              simp
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  calc
    |∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, term x μ ν| ≤
        ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, |term x μ ν| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun μ _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ν _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ μ : Fin d, ∑ ν : Fin d, (if μ=ν then 0 else 6*K) := by
      apply Finset.sum_le_sum
      intro μ _
      apply Finset.sum_le_sum
      intro ν _
      by_cases heq : μ=ν
      · subst ν
        simp [term, plaqueta, mul_assoc]
      · simpa [heq] using hb μ ν
    _ = _ := by
      have hinner (μ : Fin d) :
          (∑ ν : Fin d, if μ=ν then (0:ℝ) else 6*K) = 6*K*((d-1:ℕ):ℝ) := by
        rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin d))
          (fun ν => if μ=ν then (0:ℝ) else 6*K) (Finset.mem_univ μ)]
        simp only [if_pos rfl,add_zero]
        have heq : (∑ ν ∈ Finset.univ.erase μ, if μ=ν then (0:ℝ) else 6*K) =
            ∑ _ν ∈ Finset.univ.erase μ, 6*K := by
          apply Finset.sum_congr rfl
          intro ν hν
          simp [(Finset.ne_of_mem_erase hν).symm]
        rw [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ μ)]
        simp
        ring
      simp_rw [hinner]
      simp
      ring

theorem local_Wilson_offdiag_ratio (χ : G → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j) (β : ℝ) :
    Real.exp (-(|β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ)))) ≤
      Real.exp (-β*wilson χ U)/Real.exp (-β*wilson χ V) ∧
    Real.exp (-β*wilson χ U)/Real.exp (-β*wilson χ V) ≤
      Real.exp (|β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ))) := by
  rw [← Real.exp_sub, show -β*wilson χ U - -β*wilson χ V =
    -β*(wilson χ U-wilson χ V) by ring]
  have hB := site_perturbation_action_offdiag_bound χ K hK0 hK U V s h
  have hp : |-β*(wilson χ U-wilson χ V)| ≤ |β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ)) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hP := abs_le.mp hp
  exact ⟨Real.exp_le_exp.mpr hP.1,Real.exp_le_exp.mpr hP.2⟩


section Laws
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem local_Wilson_offdiag_density_bound [MeasurableSpace (Fin d → G)]
    (χ : G → ℝ) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun g => Real.exp (-β*wilson χ (siteUpdate U s g))) μ)
    (g : Fin d → G) :
    let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
    let D := |β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ))
    0 < (∫ h, w h ∂μ) ∧
    Real.exp (-D) ≤ w g/(∫ h, w h ∂μ) ∧
    w g/(∫ h, w h ∂μ) ≤ Real.exp D := by
  classical
  let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
  let D := |β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ))
  change (0 < (∫ h, w h ∂μ)) ∧
    Real.exp (-D) ≤ w g/(∫ h, w h ∂μ) ∧ _ 
  have hpos (h : Fin d → G) : 0 < w h := Real.exp_pos _
  have hratio (q : Fin d → G) : Real.exp (-D) ≤ w q/w g ∧ w q/w g ≤ Real.exp D := by
    apply local_Wilson_offdiag_ratio χ K hK0 hK _ _ s _ β
    intro y hy j
    simp [siteUpdate,hy]
  have hlo (q : Fin d → G) : Real.exp (-D)*w g ≤ w q :=
    (le_div_iff₀ (hpos g)).mp (hratio q).1
  have hhi (q : Fin d → G) : w q ≤ Real.exp D*w g :=
    (div_le_iff₀ (hpos g)).mp (hratio q).2
  have hL := integral_mono (μ := μ) (integrable_const (Real.exp (-D)*w g)) hi hlo
  have hH := integral_mono (μ := μ) hi (integrable_const (Real.exp D*w g)) hhi
  have hm : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [integral_const,hm,one_smul] at hL
  rw [integral_const,hm,one_smul] at hH
  have hZ : 0 < ∫ h, w h ∂μ := (mul_pos (Real.exp_pos (-D)) (hpos g)).trans_le hL
  refine ⟨hZ,(le_div_iff₀ hZ).mpr ?_,(div_le_iff₀ hZ).mpr ?_⟩
  · have hz := mul_le_mul_of_nonneg_left hH (Real.exp_pos (-D)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hz
  · have hz := mul_le_mul_of_nonneg_left hL (Real.exp_pos D).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hz


theorem siteLaw_offdiag_event_comparison (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    let D := |β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ))
    ENNReal.ofReal (Real.exp (-D))*μ A ≤ siteLaw χ U s β μ A ∧
    siteLaw χ U s β μ A ≤ ENNReal.ofReal (Real.exp D)*μ A := by
  let D := |β| * (6*K*(d:ℝ)*((d-1:ℕ):ℝ))
  have h (g : Fin d → G) :=
    local_Wilson_offdiag_density_bound χ K hK0 hK U s β μ
      (siteWeight_integrable χ hχ K hK0 hK U s β μ) g
  change ENNReal.ofReal (Real.exp (-D))*μ A ≤ siteLaw χ U s β μ A ∧
    siteLaw χ U s β μ A ≤ ENNReal.ofReal (Real.exp D)*μ A
  rw [siteLaw,withDensity_apply _ hA]
  constructor
  · rw [← Measure.restrict_apply_univ A, ← lintegral_const]
    exact lintegral_mono (fun g => ENNReal.ofReal_le_ofReal (h g).2.1)
  · rw [← Measure.restrict_apply_univ A, ← lintegral_const]
    exact lintegral_mono (fun g => ENNReal.ofReal_le_ofReal (h g).2.2)

theorem wilson_siteLaw_offdiag_minorization (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    Real.exp (-(|β| *(6*K*(d:ℝ)*((d-1:ℕ):ℝ)))) * μ.real A ≤ (siteLaw χ U s β μ).real A := by
  letI := siteLaw_probability χ hχ K hK0 hK U s β μ
  have h := (siteLaw_offdiag_event_comparison χ hχ K hK0 hK U s β μ A hA).1
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

theorem wilson_siteLaw_offdiag_influence (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    |(siteLaw χ U s β μ).real A - (siteLaw χ V s β μ).real A| ≤
      1-Real.exp (-(|β| *(6*K*(d:ℝ)*((d-1:ℕ):ℝ)))) := by
  let P := siteLaw χ U s β μ
  let Q := siteLaw χ V s β μ
  let ε := Real.exp (-(|β| *(6*K*(d:ℝ)*((d-1:ℕ):ℝ))))
  letI : IsProbabilityMeasure P := siteLaw_probability χ hχ K hK0 hK U s β μ
  letI : IsProbabilityMeasure Q := siteLaw_probability χ hχ K hK0 hK V s β μ
  have hp : ε * μ.real A ≤ P.real A :=
    wilson_siteLaw_offdiag_minorization χ hχ K hK0 hK U s β μ A hA
  have hq : ε * μ.real A ≤ Q.real A :=
    wilson_siteLaw_offdiag_minorization χ hχ K hK0 hK V s β μ A hA
  have hpc : ε * μ.real Aᶜ ≤ P.real Aᶜ :=
    wilson_siteLaw_offdiag_minorization χ hχ K hK0 hK U s β μ Aᶜ hA.compl
  have hqc : ε * μ.real Aᶜ ≤ Q.real Aᶜ :=
    wilson_siteLaw_offdiag_minorization χ hχ K hK0 hK V s β μ Aᶜ hA.compl
  have hm : μ.real A + μ.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmP : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmQ : Q.real A + Q.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmass : ε*μ.real A + ε*μ.real Aᶜ = ε := by rw [← mul_add,hm,mul_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩


#print axioms site_perturbation_action_offdiag_bound
#print axioms local_Wilson_offdiag_ratio
#print axioms local_Wilson_offdiag_density_bound
#print axioms siteLaw_offdiag_event_comparison
#print axioms wilson_siteLaw_offdiag_minorization
#print axioms wilson_siteLaw_offdiag_influence
end Laws
end ATK.BaseRedeCalibre
