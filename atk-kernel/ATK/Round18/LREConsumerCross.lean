import ATK.Round18.LRENonControlExactPort
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic

open scoped ENNReal NNReal
open MeasureTheory Filter Set
noncomputable section

/-!
Verbatim logical structure of ProjectiveSystem and EssentialNonInjectivity:
LRE/Basic.lean historical blob c83fdcd41eedff72665ba8157232512ab2a9a577.
The malformed surrounding source (placeholders, multiple mid-file imports)
is not claimed to be compiled. Exact definition and universal consumer
schema are isolated here, as for the previously certified LRE slice.
-/

universe u v
structure ProjectiveSystem (C : Type u) (D : Type v) where
  projection : C → D
  residue : C → ℝ
  residue_nonneg : ∀ u : C, 0 ≤ residue u
namespace ProjectiveSystem
variable {C : Type u} {D : Type v} (sys : ProjectiveSystem C D)
def π : C → D := sys.projection
def R : C → ℝ := sys.residue
end ProjectiveSystem
namespace LREAxioms
variable {C : Type u} {D : Type v}
def EssentialNonInjectivity (sys : ProjectiveSystem C D) : Prop :=
  ∀ d : D, ∃ u₁ u₂ : C, u₁ ≠ u₂ ∧ sys.π u₁ = d ∧ sys.π u₂ = d
end LREAxioms

namespace LREConsumerCross

/-- Both atoms have mass 1/2: a finite probability measure on the exact
    historical two-residue witness. -/
def coinMeasure : Measure LREFiniteExample.finiteSystem.C :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

theorem scaled_sum_dirac_univ {α : Type*} [MeasurableSpace α] (a b : α) :
    ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) Set.univ = 1 := by
  rw [Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ a),
    Measure.dirac_apply_of_mem (Set.mem_univ b), smul_eq_mul, mul_add]
  simp only [mul_one]
  exact ENNReal.add_halves 1

theorem coinMeasure_univ : coinMeasure Set.univ = 1 := by
  exact @scaled_sum_dirac_univ Bool ⊤ false true

theorem row2254_probability_counterexample :
    ProjectionSystem.EssentiallyNonInjective LREFiniteExample.finiteSystem coinMeasure ∧
    ¬ ProjectionSystem.NonControl LREFiniteExample.finiteSystem coinMeasure ∧
    ProjectionSystem.FiniteControlledEverywhere LREFiniteExample.finiteSystem := by
  exact ⟨LREFiniteExample.essentially_noninjective_all_measures _,
    ProjectionSystem.noncontrol_refuted _ _, LREFiniteExample.finite_bound⟩

theorem row2254_consumer_refuted :
    ¬ (∀ (sys : ProjectionSystem.{0,0}) (μ : Measure sys.C),
      ProjectionSystem.EssentiallyNonInjective sys μ → ProjectionSystem.NonControl sys μ) := by
  intro h
  exact row2254_probability_counterexample.2.1
    (h _ _ row2254_probability_counterexample.1)

/-- Every fibre is nontrivial, but the residue is perfectly constant. -/
def constantResidual : ProjectiveSystem Bool PUnit where
  projection := fun _ => PUnit.unit
  residue := fun _ => 0
  residue_nonneg := fun _ => le_rfl

theorem row2265_antecedent : LREAxioms.EssentialNonInjectivity constantResidual := by
  intro d
  cases d
  exact ⟨false, true, by decide, rfl, rfl⟩

theorem row2265_consumer_refuted :
    ¬ (∀ {C D : Type} [NormedAddCommGroup D] (sys : ProjectiveSystem C D),
      LREAxioms.EssentialNonInjectivity sys →
      ∀ ε > (0 : ℝ), ∃ u v : C,
        ‖sys.π u - sys.π v‖ < ε ∧ sys.R u ≠ sys.R v) := by
  intro h
  obtain ⟨u, v, _, hne⟩ := h constantResidual row2265_antecedent 1 (by norm_num)
  exact hne rfl

/-- Correct sufficient hypothesis for projection instability, retaining
    both equal projection and variation of the residue. -/
theorem projection_unstable_of_residue_variation {C D : Type u} [NormedAddCommGroup D]
    (sys : ProjectiveSystem C D)
    (h : ∃ u v : C, sys.π u = sys.π v ∧ sys.R u ≠ sys.R v) :
    ∀ ε > (0 : ℝ), ∃ u v : C, ‖sys.π u - sys.π v‖ < ε ∧ sys.R u ≠ sys.R v := by
  obtain ⟨u, v, hp, hn⟩ := h
  intro ε hε
  exact ⟨u, v, by simpa [hp] using hε, hn⟩

/-- In the exact historical NC definition no measure admits the premise.
    Any roadmap consumer relying on it is an empty-domain conditional
    theorem, and is not evidence about any actual projection or PDE. -/
theorem nc_empty_domain (sys : ProjectionSystem) (μ : Measure sys.C)
    (P : Prop) : ProjectionSystem.NonControl sys μ → P :=
  fun h => False.elim (ProjectionSystem.noncontrol_refuted sys μ h)

/-- Row1577 measurability premise is unnecessary solely because the
    earlier premise NC is contradictory.  Not evidence of positive
    violation for any system. -/
theorem row1577_no_measurability_needed (sys : ProjectionSystem) (μ : Measure sys.C)
    (h : ProjectionSystem.NonControl sys μ) :
    ∀ F : sys.D → ℝ≥0∞, μ {u : sys.C | F (sys.π u) < sys.R u} > 0 :=
  nc_empty_domain sys μ _ h

/-- Row2431 finite-a.e. and measurability premises are redundant in the
    literal empty NC route. Retain exact mathematical quantity and type. -/
theorem row2431_no_finite_or_measurability_needed (sys : ProjectionSystem) (μ : Measure sys.C)
    (h : ProjectionSystem.NonControl sys μ) (F : sys.D → ℝ≥0∞) :
    ∃ δ > (0 : ℝ≥0∞), μ {u : sys.C | sys.R u > F (sys.π u) + δ} ≥
      δ * μ Set.univ / 2 :=
  nc_empty_domain sys μ _ h

/-- Historical R_max uses sSup of upper bounds: always top. -/
theorem historical_upper_bound_ssup_eq_top (sys : ProjectionSystem)
    (μ : Measure sys.C) (A : Set sys.C) :
    sSup {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → sys.R u ≤ M} = ⊤ := by
  apply le_antisymm le_top
  exact le_sSup (show (⊤ : ℝ≥0∞) ∈
    {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → sys.R u ≤ M} from
      by change ∀ᵐ u ∂μ, u ∈ A → sys.R u ≤ ⊤
         exact Filter.Eventually.of_forall (fun u _ => le_top))

/-- Historical R_min uses sInf of lower bounds: always zero. -/
theorem historical_lower_bound_sinf_eq_zero (sys : ProjectionSystem)
    (μ : Measure sys.C) (A : Set sys.C) :
    sInf {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → M ≤ sys.R u} = 0 := by
  apply le_antisymm _ bot_le
  exact sInf_le (show (0 : ℝ≥0∞) ∈
    {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → M ≤ sys.R u} from
      by change ∀ᵐ u ∂μ, u ∈ A → (0 : ℝ≥0∞) ≤ sys.R u
         exact Filter.Eventually.of_forall (fun u _ => bot_le))

/-- Thus the formula called oscillation is always infinite (including
    empty sets and constant residue). It is not an oscillation. -/
theorem historical_oscillation_eq_top (sys : ProjectionSystem)
    (μ : Measure sys.C) (A : Set sys.C) :
    sSup {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → sys.R u ≤ M} -
    sInf {M : ℝ≥0∞ | ∀ᵐ u ∂μ, u ∈ A → M ≤ sys.R u} = ⊤ := by
  rw [historical_upper_bound_ssup_eq_top, historical_lower_bound_sinf_eq_zero]
  simp

/-- Row790/2429 semantic repair: replace the ill-typed coercion from
    ENNReal by toReal; curvature and measurability hypotheses are unnecessary
    only in the empty original NonControl route. -/
theorem row790_2429_empty_route_toReal (sys : ProjectionSystem) (μ : Measure sys.C)
    (h : ProjectionSystem.NonControl sys μ) (F_hat : sys.D → ℝ≥0∞) :
    ∃ ε : ℝ≥0, 0 < ε ∧
      μ {c | ‖(sys.R c).toReal - (F_hat (sys.π c)).toReal‖ > (ε : ℝ)} > 0 :=
  nc_empty_domain sys μ _ h

/-- Row2430 semantic repair. Absolute difference of ENNReal in original
    is ill-typed (no additive group); using toReal is explicitly separate. -/
theorem row2430_empty_route_toReal (sys : ProjectionSystem) (μ : Measure sys.C)
    (h : ProjectionSystem.NonControl sys μ) (predictor : sys.D → ℝ≥0∞) :
    μ {u : sys.C | |(predictor (sys.π u)).toReal - (sys.R u).toReal| > 1} > 0 :=
  nc_empty_domain sys μ _ h

/-- Meaningful finite-a.e. control, unlike the original literal top bound. -/
def FiniteControlledAE (sys : ProjectionSystem) (μ : Measure sys.C) : Prop :=
  ∃ F : sys.D → ℝ≥0∞, Measurable F ∧ (∀ d, F d < ⊤) ∧
    ∀ᵐ u ∂μ, sys.R u ≤ F (sys.π u)

/-- Countable standard data classes admit finite a.e. control precisely
    when each fibre has a finite a.e. bound. In the converse direction,
    countability is essential to combine the a.e. constraints. -/
theorem finite_ae_control_iff_fiber_bounds (sys : ProjectionSystem) (μ : Measure sys.C)
    [Countable sys.D] [MeasurableSingletonClass sys.D] :
    FiniteControlledAE sys μ ↔
      ∀ d : sys.D, ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ᵐ u ∂μ, sys.π u = d → sys.R u ≤ M := by
  constructor
  · rintro ⟨F, _, hf, hF⟩ d
    exact ⟨F d, hf d, hF.mono fun u hu hpd => by simpa [hpd] using hu⟩
  · intro h
    classical
    let F : sys.D → ℝ≥0∞ := fun d => Classical.choose (h d)
    have hF : ∀ d : sys.D, F d < ⊤ ∧
        ∀ᵐ u ∂μ, sys.π u = d → sys.R u ≤ F d :=
      fun d => Classical.choose_spec (h d)
    refine ⟨F, measurable_of_countable F, fun d => (hF d).1, ?_⟩
    have hAll : ∀ᵐ u ∂μ, ∀ d, sys.π u = d → sys.R u ≤ F d :=
      ae_all_iff.mpr fun d => (hF d).2
    exact hAll.mono fun u hu => hu (sys.π u) rfl

theorem finite_ae_noncontrol_iff_unbounded_fiber (sys : ProjectionSystem) (μ : Measure sys.C)
    [Countable sys.D] [MeasurableSingletonClass sys.D] :
    ¬ FiniteControlledAE sys μ ↔
      ∃ d : sys.D, ∀ M : ℝ≥0∞, M < ⊤ →
        ¬ (∀ᵐ u ∂μ, sys.π u = d → sys.R u ≤ M) := by
  classical
  rw [finite_ae_control_iff_fiber_bounds]
  push_neg
  rfl

end LREConsumerCross

#print axioms LREConsumerCross.coinMeasure_univ
#print axioms LREConsumerCross.row2254_probability_counterexample
#print axioms LREConsumerCross.row2254_consumer_refuted
#print axioms LREConsumerCross.row2265_antecedent
#print axioms LREConsumerCross.row2265_consumer_refuted
#print axioms LREConsumerCross.projection_unstable_of_residue_variation
#print axioms LREConsumerCross.nc_empty_domain
#print axioms LREConsumerCross.row1577_no_measurability_needed
#print axioms LREConsumerCross.row2431_no_finite_or_measurability_needed
#print axioms LREConsumerCross.historical_upper_bound_ssup_eq_top
#print axioms LREConsumerCross.historical_lower_bound_sinf_eq_zero
#print axioms LREConsumerCross.historical_oscillation_eq_top

#print axioms LREConsumerCross.row790_2429_empty_route_toReal
#print axioms LREConsumerCross.row2430_empty_route_toReal
#print axioms LREConsumerCross.finite_ae_control_iff_fiber_bounds
#print axioms LREConsumerCross.finite_ae_noncontrol_iff_unbounded_fiber
