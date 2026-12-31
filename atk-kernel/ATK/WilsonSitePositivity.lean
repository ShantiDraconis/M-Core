import ATK.WilsonSiteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Reflection positivity on the genuine even-period Wilson lattice, using a
site plane and its antipodal plane. Shared boundary links are integrated only
once. The two interiors are independent conditional on the boundary.
-/
namespace ATK.WilsonSitePositivity
open ATK.WilsonSiteMeasure ATK.WilsonSiteProduct ATK.WilsonSiteCut
open ATK.WilsonSiteReflection ATK.BaseRedeCalibre ATK.BaseWilsonMedida
open ATK.SpecialUnitaryWilsonProducer ATK.WilsonMeasurableProducer ATK.BoundedWilsonLaw
open MeasureTheory
open scoped ENNReal

variable {d m : ℕ} [NeZero (2*m)] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountable : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance suT2 : T2Space (SU N) := Topology.IsEmbedding.subtypeVal.t2Space
local instance suTopGroup : IsTopologicalGroup (SU N) where

noncomputable local instance suProbability : IsProbabilityMeasure (suHaar (N := N)) :=
  suHaar_probability

abbrev HalfConfig (τ : Fin d) (N : Type*) [Fintype N] [DecidableEq N] :=
  (B (m := m) τ → SU N) × (P (m := m) τ → SU N)

def halfCoordinates (τ : Fin d) (V : ElosP d (2*m) (SU N)) : HalfConfig (m := m) τ N :=
  (fun b => V b.1, fun p => V p.1)

def reflectP (τ : Fin d) (V : ElosP d (2*m) (SU N)) : ElosP d (2*m) (SU N) :=
  fun p => links τ (curry V) p.1 p.2

theorem halfCoordinates_assemble (τ : Fin d) (z : Configuration (m := m) τ (SU N)) :
    halfCoordinates τ (assemble τ z) = (z.1,z.2.1) := by
  apply Prod.ext
  · funext b
    exact assemble_boundary τ z b
  · funext p
    exact assemble_positive τ z p

theorem reflectP_assemble (τ : Fin d) (z : Configuration (m := m) τ (SU N)) :
    reflectP τ (assemble τ z) = assemble τ (swap τ z) := by
  funext p
  exact congrFun (congrFun (reflected_assemble τ z) p.1) p.2

theorem halfAction_independent (τ : Fin d) (b : B (m := m) τ → SU N)
    (x y y' : P (m := m) τ → SU N) :
    halfAction suTrace τ (curry (assemble τ (b,x,y))) =
      halfAction suTrace τ (curry (assemble τ (b,x,y'))) := by
  apply halfAction_local
  intro s i h
  let p : Edge d m := (s,i)
  by_cases hb : boundary τ p
  · let q : B (m := m) τ := ⟨p,hb⟩
    exact (assemble_boundary τ (b,x,y) q).trans (assemble_boundary τ (b,x,y') q).symm
  · let q : P (m := m) τ := ⟨p, h, hb⟩
    exact (assemble_positive τ (b,x,y) q).trans (assemble_positive τ (b,x,y') q).symm

theorem weight_abs_le_one (τ : Fin d) (p : Plaq d m) : |weight τ p| ≤ 1 := by
  unfold weight
  split_ifs <;> norm_num

theorem halfAction_measurable (τ : Fin d) :
    Measurable (fun V : ElosP d (2*m) (SU N) => halfAction suTrace τ (curry V)) := by
  unfold halfAction term
  exact Finset.measurable_sum _ (fun p _ => measurable_const.mul
    (measurable_const.sub (suTrace_measurable.comp (measurable_plaqueta p.1 p.2.1 p.2.2))))

noncomputable def halfBound (d m : ℕ) (N : Type*) [Fintype N] [NeZero (2*m)] : ℝ :=
  Fintype.card (Plaq d m) * (1 + (Fintype.card N : ℝ))

theorem halfAction_bound (τ : Fin d) (V : ElosP d (2*m) (SU N)) :
    |halfAction suTrace τ (curry V)| ≤ halfBound d m N := by
  unfold halfAction halfBound
  calc
    |∑ p : Plaq d m, weight τ p * term suTrace (curry V) p| ≤
      ∑ p : Plaq d m, |weight τ p * term suTrace (curry V) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Plaq d m, (1 + (Fintype.card N : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      have h : |term suTrace (curry V) p| ≤ 1 + (Fintype.card N : ℝ) := by
        unfold term
        exact (abs_sub _ _).trans (by rw [abs_one]; gcongr; exact suTrace_abs _)
      simpa only [one_mul] using mul_le_mul (weight_abs_le_one τ p) h (abs_nonneg _) zero_le_one
    _ = _ := by simp; ring

noncomputable def weightedHalf (τ : Fin d) (β : ℝ) (f : HalfConfig (m := m) τ N → ℝ)
    (bx : HalfConfig (m := m) τ N) : ℝ :=
  f bx * Real.exp (-β * halfAction suTrace τ (curry (assemble τ (bx.1,bx.2,bx.2))))

theorem weightedHalf_measurable (τ : Fin d) (β : ℝ) {f : HalfConfig (m := m) τ N → ℝ}
    (hf : Measurable f) : Measurable (weightedHalf τ β f) := by
  have hm : Measurable (fun bx : HalfConfig (m := m) τ N => assemble τ (bx.1,bx.2,bx.2)) := by
    have he : (fun bx : HalfConfig (m := m) τ N => assemble τ (bx.1,bx.2,bx.2)) =
        fun bx => assembleEquiv τ (bx.1,bx.2,bx.2) := by
      funext bx
      exact (assembleEquiv_apply τ _).symm
    rw [he]
    exact (assembleEquiv τ).measurable.comp (measurable_fst.prodMk
      (measurable_snd.prodMk measurable_snd))
  unfold weightedHalf
  exact hf.mul (Real.measurable_exp.comp (measurable_const.mul
    ((halfAction_measurable τ).comp hm)))

theorem weightedHalf_bound (τ : Fin d) (β : ℝ) {f : HalfConfig (m := m) τ N → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ bx, |f bx| ≤ C) (bx : HalfConfig (m := m) τ N) :
    |weightedHalf τ β f bx| ≤ C * Real.exp (|β| * halfBound d m N) := by
  unfold weightedHalf
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul (hb bx) _ (Real.exp_nonneg _) hC
  apply Real.exp_le_exp.mpr
  calc
    -β * halfAction suTrace τ (curry (assemble τ (bx.1,bx.2,bx.2))) ≤
      |β| * |halfAction suTrace τ (curry (assemble τ (bx.1,bx.2,bx.2)))| := by
        rw [← abs_neg β, ← abs_mul]
        exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left (halfAction_bound τ _) (abs_nonneg _)

noncomputable def reflectionIntegrand (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℝ) (V : ElosP d (2*m) (SU N)) : ℝ :=
  f (halfCoordinates τ V) * f (halfCoordinates τ (reflectP τ V)) *
    Real.exp (-β * wilson suTrace (curry V))

theorem reflection_integrand_factorize (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℝ) (z : Configuration (m := m) τ (SU N)) :
    reflectionIntegrand τ β f (assemble τ z) =
      weightedHalf τ β f (z.1,z.2.1) * weightedHalf τ β f (z.1,z.2.2) := by
  rcases z with ⟨b,x,y⟩
  unfold reflectionIntegrand weightedHalf
  rw [reflectP_assemble, halfCoordinates_assemble, halfCoordinates_assemble,
    actual_su_exact_half_split τ, reflected_assemble]
  change f (b,x) * f (b,y) *
    Real.exp (-β * (halfAction suTrace τ (curry (assemble τ (b,x,y))) +
      halfAction suTrace τ (curry (assemble τ (b,y,x))))) = _
  rw [halfAction_independent τ b x y x, halfAction_independent τ b y x y,
    mul_add, Real.exp_add]
  ring

/-- Fubini expresses the reflection form as an integral of real squares. -/
theorem reflection_square_integral (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ bx, |f bx| ≤ C) :
    (∫ V, reflectionIntegrand τ β f V ∂(Measure.pi fun _ : Edge d m => suHaar)) =
      ∫ b, (∫ x, weightedHalf τ β f (b,x) ∂(halfMeasure suHaar τ))^2
        ∂(boundaryMeasure suHaar τ) := by
  let g := weightedHalf τ β f
  let J : Configuration (m := m) τ (SU N) → ℝ :=
    fun z => g (z.1,z.2.1) * g (z.1,z.2.2)
  have hg : Measurable g := weightedHalf_measurable τ β hf
  have hJ : Measurable J := (hg.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).mul
    (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hbound : ∀ z, ‖J z‖ ≤ (C * Real.exp (|β| * halfBound d m N))^2 := by
    intro z
    rw [Real.norm_eq_abs, show J z = g (z.1,z.2.1) * g (z.1,z.2.2) by rfl, abs_mul, pow_two]
    exact mul_le_mul (weightedHalf_bound τ β hC hb _) (weightedHalf_bound τ β hC hb _)
      (abs_nonneg _) (by positivity)
  letI : IsProbabilityMeasure (freeProduct (m := m) (suHaar (N := N)) τ) := by
    unfold freeProduct
    infer_instance
  have hi : Integrable J (freeProduct suHaar τ) :=
    Integrable.of_bound hJ.aestronglyMeasurable _ (ae_of_all _ hbound)
  rw [← (actual_su_assemble_preserves (m := m) (N := N) τ).integral_comp']
  have he : (fun z => reflectionIntegrand τ β f (assembleEquiv τ z)) = J := by
    funext z
    rw [assembleEquiv_apply, reflection_integrand_factorize]
  rw [he]
  change ∫ z, J z ∂((boundaryMeasure suHaar τ).prod
    ((halfMeasure suHaar τ).prod (halfMeasure suHaar τ))) = _
  rw [integral_prod J hi]
  apply integral_congr_ae
  filter_upwards [] with b
  change (∫ z : (P (m := m) τ → SU N) × (P (m := m) τ → SU N),
      g (b,z.1) * g (b,z.2) ∂((halfMeasure suHaar τ).prod (halfMeasure suHaar τ))) = _
  simpa only [pow_two, g] using (integral_prod_mul (μ := halfMeasure (m := m) (suHaar (N := N)) τ) (ν := halfMeasure (m := m) (suHaar (N := N)) τ) (fun x => g (b,x)) (fun x => g (b,x)))

theorem actual_su_reflection_positive_unnormalized (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ bx, |f bx| ≤ C) :
    0 ≤ ∫ V, reflectionIntegrand τ β f V ∂(Measure.pi fun _ : Edge d m => suHaar) := by
  rw [reflection_square_integral τ β f hf hC hb]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Positivity for the actual normalized Wilson probability measure. -/
theorem actual_su_reflection_positive (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ bx, |f bx| ≤ C) :
    0 ≤ ∫ V, f (halfCoordinates τ V) * f (halfCoordinates τ (reflectP τ V))
      ∂(suWilson (N := N) d (2*m) β) := by
  unfold suWilson normalizedWilson
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (measurable_pesoWilson suTrace_measurable β) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun V : ElosP d (2*m) (SU N) =>
      (pesoWilson suTrace β V).toReal •
        (f (halfCoordinates τ V) * f (halfCoordinates τ (reflectP τ V)))) =
      reflectionIntegrand τ β f := by
    funext V
    unfold pesoWilson reflectionIntegrand
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    ring
  rw [he]
  exact mul_nonneg ENNReal.toReal_nonneg (actual_su_reflection_positive_unnormalized τ β f hf hC hb)

#print axioms halfCoordinates_assemble
#print axioms reflectP_assemble
#print axioms halfAction_independent
#print axioms weight_abs_le_one
#print axioms halfAction_measurable
#print axioms halfAction_bound
#print axioms weightedHalf_measurable
#print axioms weightedHalf_bound
#print axioms reflection_integrand_factorize
#print axioms reflection_square_integral
#print axioms actual_su_reflection_positive_unnormalized
#print axioms actual_su_reflection_positive
end ATK.WilsonSitePositivity
