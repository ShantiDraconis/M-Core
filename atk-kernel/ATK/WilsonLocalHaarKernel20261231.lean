import ATK.WilsonLocalPerturbation20261231
import ATK.BoundedWilsonLaw
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-! Rigorous one-site probability kernel for the original Wilson action.
The exterior configuration is fixed and all outgoing links at one site
are integrated against the local probability law. The integrability is
derived from the original measurable and bounded trace; not a hypothesis. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open ATK.BaseWilsonMedida
variable {d L : ℕ} [NeZero L] {G : Type*}
  [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

noncomputable def siteWeight (χ : G → ℝ) (U : Elos d L G)
    (s : Sitio d L) (β : ℝ) (g : Fin d → G) : ℝ :=
  Real.exp (-β*wilson χ (siteUpdate U s g))

theorem siteUpdate_measurable (U : Elos d L G) (s : Sitio d L) :
    Measurable (fun g : Fin d → G => fun p : Sitio d L × Fin d => siteUpdate U s g p.1 p.2) := by
  classical
  apply Measurable.of_eval
  intro p
  by_cases h : p.1=s
  · simpa [siteUpdate,h] using (measurable_pi_apply p.2 :
      Measurable (fun g : Fin d → G => g p.2))
  · simp [siteUpdate,h]

theorem siteWeight_measurable (χ : G → ℝ) (hχ : Measurable χ)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) :
    Measurable (siteWeight χ U s β) := by
  classical
  have hlink (x : Sitio d L) (i : Fin d) :
      Measurable (fun g : Fin d → G => siteUpdate U s g x i) := by
    by_cases h : x=s
    · simpa only [siteUpdate,if_pos h] using
        (measurable_pi_apply i : Measurable (fun g : Fin d → G => g i))
    · simp only [siteUpdate,if_neg h]
      exact measurable_const
  have hplaq (x : Sitio d L) (i j : Fin d) :
      Measurable (fun g : Fin d → G => plaqueta (siteUpdate U s g) x i j) := by
    unfold plaqueta
    exact (((hlink x i).mul (hlink (x+e i) j)).mul
      (hlink (x+e j) i).inv).mul (hlink x j).inv
  have hs : Measurable (fun g : Fin d → G => wilson χ (siteUpdate U s g)) := by
    unfold wilson
    exact Finset.measurable_sum _ (fun x _ =>
      Finset.measurable_sum _ (fun i _ =>
        Finset.measurable_sum _ (fun j _ => measurable_const.sub (hχ.comp (hplaq x i j)))))
  unfold siteWeight
  exact Real.measurable_exp.comp ((measurable_const :
    Measurable (fun _ : Fin d → G => -β)).mul hs)

theorem siteWeight_integrable (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] : Integrable (siteWeight χ U s β) μ := by
  let g₀ : Fin d → G := fun _ => 1
  let B := Real.exp (|β| *(6*K*(d:ℝ)^2)) * siteWeight χ U s β g₀
  apply Integrable.of_bound (siteWeight_measurable χ hχ U s β).aestronglyMeasurable B
  filter_upwards [] with g
  have h := (local_Wilson_boltzmann_ratio χ K hK0 hK (siteUpdate U s g)
    (siteUpdate U s g₀) s (by intro y hy j; simp [siteUpdate,hy]) β).2
  have hp : 0 < siteWeight χ U s β g₀ := Real.exp_pos _
  change siteWeight χ U s β g/siteWeight χ U s β g₀ ≤ _ at h
  have hg : 0 < siteWeight χ U s β g := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_pos hg]
  exact (div_le_iff₀ hp).mp h

noncomputable def sitePartition (χ : G → ℝ) (U : Elos d L G)
    (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G)) : ℝ :=
  ∫ g, siteWeight χ U s β g ∂μ

theorem sitePartition_pos (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] : 0 < sitePartition χ U s β μ :=
  (local_Wilson_density_bound χ K hK0 hK U s β μ
      (siteWeight_integrable χ hχ K hK0 hK U s β μ) (fun _ => 1)).1

noncomputable def siteDensity (χ : G → ℝ) (U : Elos d L G)
    (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G)) (g : Fin d → G) : ℝ :=
  siteWeight χ U s β g / sitePartition χ U s β μ

theorem siteDensity_measurable (χ : G → ℝ) (hχ : Measurable χ)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G)) :
    Measurable (siteDensity χ U s β μ) :=
  (siteWeight_measurable χ hχ U s β).div_const _

theorem siteDensity_integrable (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] : Integrable (siteDensity χ U s β μ) μ :=
  (siteWeight_integrable χ hχ K hK0 hK U s β μ).div_const _

theorem siteDensity_integral_one (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] : ∫ g, siteDensity χ U s β μ g ∂μ = 1 := by
  unfold siteDensity
  rw [integral_div]
  exact div_self (sitePartition_pos χ hχ K hK0 hK U s β μ).ne'

noncomputable def siteLaw (χ : G → ℝ) (U : Elos d L G)
    (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G)) : Measure (Fin d → G) :=
  μ.withDensity (fun g => ENNReal.ofReal (siteDensity χ U s β μ g))

theorem siteLaw_probability (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (siteLaw χ U s β μ) := by
  constructor
  rw [siteLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (siteDensity_integrable χ hχ K hK0 hK U s β μ)]
  · rw [siteDensity_integral_one χ hχ K hK0 hK U s β μ, ENNReal.ofReal_one]
  · filter_upwards [] with g
    exact div_nonneg (Real.exp_pos _).le (sitePartition_pos χ hχ K hK0 hK U s β μ).le

theorem siteDensity_deviation (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] (g : Fin d → G) :
    |siteDensity χ U s β μ g-1| ≤ Real.exp (|β| *(6*K*(d:ℝ)^2))-1 :=
  local_Wilson_density_deviation χ K hK0 hK U s β μ
    (siteWeight_integrable χ hχ K hK0 hK U s β μ) g


/-- Measure comparison for every measurable local event. This compares the
actual normalized measure, not merely an unnormalized weight. -/
theorem siteLaw_event_comparison (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ) (μ : Measure (Fin d → G))
    [IsProbabilityMeasure μ] (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    let D := |β| * (6*K*(d:ℝ)^2)
    ENNReal.ofReal (Real.exp (-D))*μ A ≤ siteLaw χ U s β μ A ∧
    siteLaw χ U s β μ A ≤ ENNReal.ofReal (Real.exp D)*μ A := by
  let D := |β| * (6*K*(d:ℝ)^2)
  have h (g : Fin d → G) :=
    local_Wilson_density_bound χ K hK0 hK U s β μ
      (siteWeight_integrable χ hχ K hK0 hK U s β μ) g
  change ENNReal.ofReal (Real.exp (-D))*μ A ≤ siteLaw χ U s β μ A ∧
    siteLaw χ U s β μ A ≤ ENNReal.ofReal (Real.exp D)*μ A
  rw [siteLaw,withDensity_apply _ hA]
  constructor
  · rw [← Measure.restrict_apply_univ A, ← lintegral_const]
    exact lintegral_mono (fun g => ENNReal.ofReal_le_ofReal (h g).2.1)
  · rw [← Measure.restrict_apply_univ A, ← lintegral_const]
    exact lintegral_mono (fun g => ENNReal.ofReal_le_ofReal (h g).2.2)

#print axioms siteLaw_event_comparison
#print axioms siteUpdate_measurable
#print axioms siteWeight_measurable
#print axioms siteWeight_integrable
#print axioms sitePartition_pos
#print axioms siteDensity_measurable
#print axioms siteDensity_integrable
#print axioms siteDensity_integral_one
#print axioms siteLaw_probability
#print axioms siteDensity_deviation

end ATK.BaseRedeCalibre
