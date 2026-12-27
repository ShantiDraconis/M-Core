/- Source-only adapter for official Lean 4.35 replay. No ledger debit. -/
import ATK.WilsonSiteComplex
import ATK.OSBoundaryForms

namespace ATK.WilsonBoundaryAdapter
open ATK.WilsonSiteComplex ATK.WilsonSitePositivity ATK.WilsonSiteReflection
open ATK.WilsonSiteProduct ATK.WilsonSiteMeasure ATK.WilsonSiteCut
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer ATK.BoundedWilsonLaw
open MeasureTheory
open scoped ComplexConjugate
variable {d m : ℕ} [NeZero (2*m)] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val

noncomputable def weighted (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℂ) (bx : HalfConfig (m := m) τ N) : ℂ :=
  f bx * (weightedHalf τ β (fun _ => (1:ℝ)) bx : ℂ)

theorem weighted_measurable (τ : Fin d) (β : ℝ)
    {f : HalfConfig (m := m) τ N → ℂ} (hf : Measurable f) :
    Measurable (weighted τ β f) :=
  hf.mul (Complex.continuous_ofReal.measurable.comp
    (weightedHalf_measurable τ β measurable_const))

theorem weighted_bound (τ : Fin d) (β : ℝ)
    {f : HalfConfig (m := m) τ N → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ bx, ‖f bx‖ ≤ C) (bx : HalfConfig (m := m) τ N) :
    ‖weighted τ β f bx‖ ≤ C * Real.exp (|β|*halfBound d m N) := by
  unfold weighted
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := weightedHalf_bound (N := N) τ β
    (f := fun _ => (1:ℝ)) (C := 1) (by norm_num)
    (by intro x; norm_num) bx
  rw [one_mul] at h
  exact mul_le_mul (hb bx) h (abs_nonneg _) hC

noncomputable def integrand (τ : Fin d) (β : ℝ)
    (f g : HalfConfig (m := m) τ N → ℂ) (V : ElosP d (2*m) (SU N)) :=
  conj (f (halfCoordinates τ (reflectP τ V))) * g (halfCoordinates τ V) *
    (Real.exp (-β * wilson suTrace (curry V)):ℂ)

theorem integrand_factor (τ : Fin d) (β : ℝ)
    (f g : HalfConfig (m := m) τ N → ℂ)
    (z : Configuration (m := m) τ (SU N)) :
    integrand τ β f g (assemble τ z) =
      conj (weighted τ β f (z.1,z.2.2)) * weighted τ β g (z.1,z.2.1) := by
  rcases z with ⟨b,x,y⟩
  unfold integrand weighted weightedHalf
  rw [reflectP_assemble,halfCoordinates_assemble,halfCoordinates_assemble,
    actual_su_exact_half_split τ,reflected_assemble]
  change conj (f (b,y))*g (b,x) *
    (Real.exp (-β*(halfAction suTrace τ (curry (assemble τ (b,x,y)))+
      halfAction suTrace τ (curry (assemble τ (b,y,x))))):ℂ) = _
  rw [halfAction_independent τ b x y x,halfAction_independent τ b y x y,
      mul_add,Real.exp_add]
  push_cast
  simp only [one_mul,map_mul,Complex.conj_ofReal]
  ring

theorem unnormalized_mixed (τ : Fin d) (β : ℝ)
    (f g : HalfConfig (m := m) τ N → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ bx, ‖f bx‖ ≤ C) (hd : ∀ bx, ‖g bx‖ ≤ D) :
    (∫ V, integrand τ β f g V ∂(Measure.pi fun _ : Edge d m => suHaar)) =
      ∫ b, conj (OSBoundaryForms.amplitude (halfMeasure suHaar τ) (weighted τ β f) b) *
        OSBoundaryForms.amplitude (halfMeasure suHaar τ) (weighted τ β g) b
        ∂(boundaryMeasure suHaar τ) := by
  letI := suHaar_probability (N := N)
  letI : IsProbabilityMeasure (boundaryMeasure (m := m) (suHaar (N := N)) τ) := by
    unfold boundaryMeasure
    infer_instance
  letI : IsProbabilityMeasure (halfMeasure (m := m) (suHaar (N := N)) τ) := by
    unfold halfMeasure
    infer_instance
  rw [← (actual_su_assemble_preserves (m := m) (N := N) τ).integral_comp']
  have he : (fun z => integrand τ β f g (assembleEquiv τ z)) =
    fun z => conj (weighted τ β f (z.1,z.2.2)) * weighted τ β g (z.1,z.2.1) := by
    funext z
    rw [assembleEquiv_apply,integrand_factor]
  rw [he]
  change OSBoundaryForms.mixed (boundaryMeasure suHaar τ) (halfMeasure suHaar τ)
    (weighted τ β f) (weighted τ β g) = _
  exact OSBoundaryForms.mixed_factorization _ _ (weighted_measurable τ β hf)
    (weighted_measurable τ β hg) (by positivity) (by positivity)
    (weighted_bound τ β hC hb) (weighted_bound τ β hD hd)

/-- The normalizing partition multiplier is retained explicitly. -/
theorem normalized_mixed (τ : Fin d) (β : ℝ)
    (f g : HalfConfig (m := m) τ N → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ bx, ‖f bx‖ ≤ C) (hd : ∀ bx, ‖g bx‖ ≤ D) :
    (∫ V, conj (f (halfCoordinates τ (reflectP τ V))) * g (halfCoordinates τ V)
        ∂(suWilson (N := N) d (2*m) β)) =
      ((partition (suTrace (N := N)) suHaar d (2*m) β)⁻¹).toReal •
        (∫ b, conj (OSBoundaryForms.amplitude (halfMeasure suHaar τ) (weighted τ β f) b) *
        OSBoundaryForms.amplitude (halfMeasure suHaar τ) (weighted τ β g) b
        ∂(boundaryMeasure suHaar τ)) := by
  unfold suWilson normalizedWilson
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (measurable_pesoWilson suTrace_measurable β) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun V : ElosP d (2*m) (SU N) =>
      (pesoWilson suTrace β V).toReal •
        (conj (f (halfCoordinates τ (reflectP τ V))) * g (halfCoordinates τ V))) =
      integrand τ β f g := by
    funext V
    unfold pesoWilson integrand
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    push_cast
    simp only [Complex.real_smul]
    ring
  rw [he,unnormalized_mixed τ β f g hf hg hC hD hb hd]

#print axioms normalized_mixed
#print axioms weighted_measurable
#print axioms weighted_bound
#print axioms integrand_factor
#print axioms unnormalized_mixed
end ATK.WilsonBoundaryAdapter
