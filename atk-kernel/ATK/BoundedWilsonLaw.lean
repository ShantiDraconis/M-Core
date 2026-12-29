import ATK.WilsonMeasurableProducer
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory
open scoped ENNReal
namespace ATK.BoundedWilsonLaw
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.WilsonMeasurableProducer
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable {d L : ℕ} [NeZero L]
/-- Exact uniform bound on the finite-lattice Wilson action. -/
def actionBound (d L : ℕ) (n : ℝ) : ℝ := (L : ℝ)^d * (d : ℝ)^2 * (1 + n)

theorem abs_wilson_le (χ : G → ℝ) (C : ℝ) (hχ : ∀ U, |χ U| ≤ C) (V : ElosP d L G) :
    |wilson χ (curry V)| ≤ actionBound d L C := by
  classical
  unfold wilson
  calc
    |∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
      (1 - χ (plaqueta (curry V) x i j))| ≤
       ∑ x : Sitio d L, |∑ i : Fin d, ∑ j : Fin d,
      (1 - χ (plaqueta (curry V) x i j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Sitio d L, ∑ i : Fin d, |∑ j : Fin d,
      (1 - χ (plaqueta (curry V) x i j))| :=
       Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
      |1 - χ (plaqueta (curry V) x i j)| :=
       Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun i _ =>
         Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _ : Sitio d L, ∑ _ : Fin d, ∑ _ : Fin d, (1 + C) := by
      refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => ?_)))
      exact (abs_sub _ _).trans (by rw [abs_one]; gcongr; exact hχ _)
    _ = _ := by simp [actionBound, Sitio, Fintype.card_fun, pow_two, mul_assoc]; ring

theorem weight_bounds (χ : G → ℝ) (C : ℝ) (hχ : ∀ U, |χ U| ≤ C) (β : ℝ) (V : ElosP d L G) :
    ENNReal.ofReal (Real.exp (-|β| * actionBound d L C)) ≤
      pesoWilson χ β V ∧
    pesoWilson χ β V ≤
      ENNReal.ofReal (Real.exp (|β| * actionBound d L C)) := by
  have h := abs_wilson_le χ C hχ V
  have hh : |(-β) * wilson χ (curry V)| ≤ |β| * actionBound d L C := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [abs_le] at hh
  unfold pesoWilson
  constructor
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith [hh.1]
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh.2)

theorem partition_bounds (χ : G → ℝ) (C : ℝ) (hχ : ∀ U, |χ U| ≤ C) (μ : Measure G) [IsProbabilityMeasure μ]
    (β : ℝ) :
    ENNReal.ofReal (Real.exp (-|β| * actionBound d L C)) ≤
      (∫⁻ V : ElosP d L G, pesoWilson χ β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ∧
    (∫⁻ V : ElosP d L G, pesoWilson χ β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ≤
      ENNReal.ofReal (Real.exp (|β| * actionBound d L C)) := by
  let π : Measure (ElosP d L G) := Measure.pi fun _ => μ
  have hπ : π Set.univ = 1 := by simp [π, Measure.pi_univ]
  constructor
  · calc
     _ = ∫⁻ _ : ElosP d L G,
       ENNReal.ofReal (Real.exp (-|β| * actionBound d L C)) ∂π := by
        rw [lintegral_const, hπ, mul_one]
     _ ≤ _ := lintegral_mono (fun V => (weight_bounds χ C hχ β V).1)
  · calc
     _ ≤ ∫⁻ _ : ElosP d L G,
       ENNReal.ofReal (Real.exp (|β| * actionBound d L C)) ∂π :=
        lintegral_mono (fun V => (weight_bounds χ C hχ β V).2)
     _ = _ := by rw [lintegral_const, hπ, mul_one]

theorem partition_pos_finite (χ : G → ℝ) (C : ℝ) (hχ : ∀ U, |χ U| ≤ C) (μ : Measure G) [IsProbabilityMeasure μ]
    (β : ℝ) :
    0 < (∫⁻ V : ElosP d L G, pesoWilson χ β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) ∧
    (∫⁻ V : ElosP d L G, pesoWilson χ β V
        ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)) < ⊤ := by
  have h := partition_bounds (d := d) (L := L) χ C hχ μ β
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h.1,
    lt_of_le_of_lt h.2 ENNReal.ofReal_lt_top⟩

noncomputable def partition (χ : G → ℝ) (μ : Measure G) (d L : ℕ) [NeZero L]
    (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ V : ElosP d L G, pesoWilson χ β V
    ∂(Measure.pi fun _ : Sitio d L × Fin d => μ)

/-- The exact normalization of a finite-lattice Wilson law. -/
noncomputable def normalizedWilson (χ : G → ℝ) (μ : Measure G) (d L : ℕ) [NeZero L]
    (β : ℝ) : Measure (ElosP d L G) :=
  (partition χ μ d L β)⁻¹ • (Measure.pi fun _ : Sitio d L × Fin d => μ).withDensity
    (pesoWilson χ β)

theorem normalizedWilson_probability (χ : G → ℝ) (C : ℝ) (hχ : ∀ U, |χ U| ≤ C) (μ : Measure G)
    [IsProbabilityMeasure μ] (β : ℝ) :
    IsProbabilityMeasure (normalizedWilson χ μ d L β) := by
  constructor
  unfold normalizedWilson
  rw [Measure.smul_apply, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  change (partition χ μ d L β)⁻¹ * partition χ μ d L β = 1
  have h := partition_pos_finite (d := d) (L := L) χ C hχ μ β
  exact ENNReal.inv_mul_cancel (ne_of_gt h.1) (ne_of_lt h.2)

theorem normalized_gauge_invariance (χ : G → ℝ) (hm : Measurable χ) (hc : Classe χ) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ)
    {O : ElosP d L G → ℝ≥0∞}
    (hO : Measurable O) (g : Calibre d L G) :
    ∫⁻ V, O (acaoP g V) ∂(normalizedWilson χ μ d L β) =
    ∫⁻ V, O V ∂(normalizedWilson χ μ d L β) := by
  have hOg : Measurable (fun V => O (acaoP g V)) :=
    hO.comp (acao_preserva μ g).measurable
  unfold normalizedWilson
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pesoWilson hm β) hOg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pesoWilson hm β) hO]
  simp only [Pi.mul_apply, mul_comm (pesoWilson χ β _)]
  exact congrArg (fun a => (partition χ μ d L β)⁻¹ • a) (original_consumer μ hm hc β hO g)




theorem normalized_gauge_measurePreserving (χ : G → ℝ) (hm : Measurable χ) (hc : Classe χ)
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (β : ℝ) (g : Calibre d L G) :
    MeasurePreserving (acaoP g) (normalizedWilson χ μ d L β) (normalizedWilson χ μ d L β) := by
  have hg := (acao_preserva μ g).measurable
  refine ⟨hg, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hg hs]
  let F : ElosP d L G → ℝ≥0∞ := s.indicator 1
  have hF : Measurable F := measurable_const.indicator hs
  have h := normalized_gauge_invariance χ hm hc μ β hF g
  have heq : (fun V => F (acaoP g V)) = (acaoP g ⁻¹' s).indicator 1 := by
    classical
    funext V
    by_cases hz : acaoP g V ∈ s <;> simp [F, Set.indicator, hz]
  rw [heq, lintegral_indicator_one (hg hs)] at h
  change _ = ∫⁻ V, s.indicator 1 V ∂(normalizedWilson χ μ d L β) at h
  rwa [lintegral_indicator_one hs] at h

#print axioms abs_wilson_le
#print axioms weight_bounds
#print axioms partition_bounds
#print axioms partition_pos_finite
#print axioms normalizedWilson_probability
#print axioms normalized_gauge_invariance
#print axioms normalized_gauge_measurePreserving
end ATK.BoundedWilsonLaw
