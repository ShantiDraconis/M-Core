import ATK.WilsonSiteMarkovKernel20261231
import ATK.WilsonSUConditionalRectangle20261231

/-! Exact finite-volume upper bound on conditional event influence,
using common Haar minorization and preservation of the complementary
event. This is not the physical Hamiltonian spectral gap. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open ATK.BaseWilsonMedida
variable {d L : ℕ} [NeZero L] {G : Type*}
 [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem wilson_siteLaw_real_minorization (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    Real.exp (-(|β| *(6*K*(d:ℝ)^2))) * μ.real A ≤ (siteLaw χ U s β μ).real A := by
  letI := siteLaw_probability χ hχ K hK0 hK U s β μ
  have h := (siteLaw_event_comparison χ hχ K hK0 hK U s β μ A hA).1
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

theorem wilson_siteLaw_conditional_influence (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    |(siteLaw χ U s β μ).real A - (siteLaw χ V s β μ).real A| ≤
      1-Real.exp (-(|β| *(6*K*(d:ℝ)^2))) := by
  let P := siteLaw χ U s β μ
  let Q := siteLaw χ V s β μ
  let ε := Real.exp (-(|β| *(6*K*(d:ℝ)^2)))
  letI : IsProbabilityMeasure P := siteLaw_probability χ hχ K hK0 hK U s β μ
  letI : IsProbabilityMeasure Q := siteLaw_probability χ hχ K hK0 hK V s β μ
  have hp : ε * μ.real A ≤ P.real A :=
    wilson_siteLaw_real_minorization χ hχ K hK0 hK U s β μ A hA
  have hq : ε * μ.real A ≤ Q.real A :=
    wilson_siteLaw_real_minorization χ hχ K hK0 hK V s β μ A hA
  have hpc : ε * μ.real Aᶜ ≤ P.real Aᶜ :=
    wilson_siteLaw_real_minorization χ hχ K hK0 hK U s β μ Aᶜ hA.compl
  have hqc : ε * μ.real Aᶜ ≤ Q.real Aᶜ :=
    wilson_siteLaw_real_minorization χ hχ K hK0 hK V s β μ Aᶜ hA.compl
  have hm : μ.real A + μ.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmP : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmQ : Q.real A + Q.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmass : ε*μ.real A + ε*μ.real Aᶜ = ε := by rw [← mul_add,hm,mul_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The influence coefficient is strictly below one at every finite
coupling, but this alone does not imply a uniform physical mass gap. -/
theorem wilson_siteLaw_influence_lt_one (K β : ℝ) (d : ℕ) :
    1-Real.exp (-(|β| *(6*K*(d:ℝ)^2))) < 1 := by
  linarith [Real.exp_pos (-(|β| *(6*K*(d:ℝ)^2)))]

#print axioms wilson_siteLaw_real_minorization
#print axioms wilson_siteLaw_conditional_influence
#print axioms wilson_siteLaw_influence_lt_one
end ATK.BaseRedeCalibre
