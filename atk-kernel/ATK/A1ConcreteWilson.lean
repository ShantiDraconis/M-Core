import ATK.A1WilsonExactSlice
import Mathlib.Data.PNat.Basic

/-!
A concrete finite periodic four-dimensional SU(n) lattice family.
The original A1 B1 and B2 types are instantiated with actual Wilson probability measures
and trace observables. Reflection and transfer propositions are passed through unchanged
as open fields; no proof of either or of continuum convergence is asserted here.
-/
open MeasureTheory
open scoped ENNReal
namespace ATK.A1ConcreteWilson
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida
open ATK.SpecialUnitaryWilsonProducer
open MCore.YangMills.A1

variable (n : ℕ)
abbrev Gauge := SU (Fin n)
noncomputable local instance gaugeMeasurable : MeasurableSpace (Gauge n) := borel _
abbrev Cutoff := {a : ℝ // 0 < a}
abbrev Volume := ℕ+
abbrev GaugeFamily := (L : Volume) → Calibre 4 (L : ℕ) (Gauge n)
abbrev PlaquetteFamily := (L : Volume) → Sitio 4 (L : ℕ) × Fin 4 × Fin 4
abbrev Obs := Unit ⊕ PlaquetteFamily
abbrev State (L : Volume) := ElosP 4 (L : ℕ) (Gauge n)

noncomputable def fiber (β : Cutoff → Volume → ℝ) (a : Cutoff) (L : Volume) :
    RegulatedMeasureFiber where
  State := State n L
  measurable := inferInstance
  measure := suWilson (N := Fin n) 4 (L : ℕ) (β a L)

def action (g : GaugeFamily n) (L : Volume) (V : State n L) : State n L :=
  acaoP (g L) V

noncomputable def observable (O : Obs) (L : Volume) (V : State n L) : ℝ :=
  match O with
  | Sum.inl _ => wilson suTrace (curry V)
  | Sum.inr f => suTrace (plaqueta (curry V) (f L).1 (f L).2.1 (f L).2.2)

theorem actual_action_measurable (L : Volume) (g : GaugeFamily n) :
    Measurable (action n g L) :=
  (actual_su_measurePreserving (β := 0) (g L)).measurable

theorem actual_measure_invariance (β : Cutoff → Volume → ℝ) (a : Cutoff) (L : Volume)
    (g : GaugeFamily n) :
    Measure.map (action n g L) (suWilson (N := Fin n) 4 (L : ℕ) (β a L)) =
      suWilson (N := Fin n) 4 (L : ℕ) (β a L) :=
  (actual_su_measurePreserving (β a L) (g L)).map_eq

theorem actual_observable_invariance (O : Obs) (L : Volume) (g : GaugeFamily n)
    (V : State n L) : observable n O L (action n g L V) = observable n O L V := by
  cases O with
  | inl u =>
    simp only [observable, action, curry_acaoP]
    exact wilson_invariante suTrace_class (g L) (curry V)
  | inr f =>
    simp only [observable, action, curry_acaoP]
    exact observavel_invariante suTrace_class (g L) (curry V) (f L).1 (f L).2.1 (f L).2.2

def signature : ModelSignature where
  Dimension := Fin 4
  GaugeGroup := GaugeFamily n
  Regulator := Cutoff
  Volume := Volume
  Coupling := ℝ
  Action := ℝ
  Observable := Obs

/-- The two remaining legacy opaque propositions are retained without assuming
or inhabiting them. The data fields are actual finite lattice objects. -/
noncomputable def construction (β : Cutoff → Volume → ℝ)
    (reflection transfer : Prop) : RegulatedYM4Construction where
  Signature := signature n
  fiber := fiber n β
  admissible := fun a L => 0 < a.val ∧ 0 < ((show Volume from L) : ℕ)
  GaugeAction := fun _ L g V => action n g L V
  ObservableValue := ℝ
  observable := fun _ L O V => observable n O L V
  gaugeInvariantMeasure := ∀ a L g,
    Measure.map (action n g L) (suWilson (N := Fin n) 4 (L : ℕ) (β a L)) =
      suWilson (N := Fin n) 4 (L : ℕ) (β a L)
  gaugeInvariantObservables := ∀ O L g V, observable n O L (action n g L V) = observable n O L V
  reflectionPositive := reflection
  positiveTransferOperator := transfer

theorem B1_exact (β : Cutoff → Volume → ℝ) (reflection transfer : Prop) :
    MeasureInvariance (construction n β reflection transfer) := by
  constructor
  · intro a L g
    exact actual_action_measurable n L g
  · intro a L g
    exact actual_measure_invariance n β a L g

theorem B2_exact (β : Cutoff → Volume → ℝ) (reflection transfer : Prop) :
    ObservableInvariance (construction n β reflection transfer) :=
  ⟨fun _ L O g V => actual_observable_invariance n O L g V⟩

theorem B1_B2_exact (β : Cutoff → Volume → ℝ) (reflection transfer : Prop) :
    MeasureInvariance (construction n β reflection transfer) ∧
    ObservableInvariance (construction n β reflection transfer) :=
  ⟨B1_exact n β reflection transfer, B2_exact n β reflection transfer⟩

theorem every_fiber_probability (β : Cutoff → Volume → ℝ) (a : Cutoff) (L : Volume) :
    IsProbabilityMeasure (suWilson (N := Fin n) 4 (L : ℕ) (β a L)) :=
  actual_su_probability (β a L)


-- The family quantifiers do not lose an individual lattice gauge transform or plaquette.
theorem gauge_family_surjective (L : Volume) (g : Calibre 4 (L : ℕ) (Gauge n)) :
    ∃ G : GaugeFamily n, G L = g := by
  classical
  let G : GaugeFamily n := fun L' => if h : L' = L then h.symm ▸ g else fun _ => 1
  refine ⟨G, ?_⟩
  simp [G]

theorem plaquette_family_surjective (L : Volume) (x : Sitio 4 (L : ℕ)) (i j : Fin 4) :
    ∃ P : PlaquetteFamily, P L = (x, i, j) := by
  classical
  let P : PlaquetteFamily := fun L' =>
    if h : L' = L then h.symm ▸ (x, i, j) else (0, 0, 0)
  refine ⟨P, ?_⟩
  simp [P]

theorem local_observable_coverage (L : Volume) (x : Sitio 4 (L : ℕ)) (i j : Fin 4) :
    ∃ O : Obs, ∀ V : State n L,
      observable n O L V = suTrace (plaqueta (curry V) x i j) := by
  obtain ⟨P, hP⟩ := plaquette_family_surjective L x i j
  refine ⟨Sum.inr P, fun V => ?_⟩
  simp [observable, hP]

theorem local_gauge_coverage (β : Cutoff → Volume → ℝ) (a : Cutoff) (L : Volume)
    (g : Calibre 4 (L : ℕ) (Gauge n)) :
    Measure.map (acaoP g) (suWilson (N := Fin n) 4 (L : ℕ) (β a L)) =
      suWilson (N := Fin n) 4 (L : ℕ) (β a L) := by
  obtain ⟨G, hG⟩ := gauge_family_surjective n L g
  have heq : action n G L = acaoP g := by
    funext V
    change acaoP (G L) V = acaoP g V
    rw [hG]
  rw [← heq]
  exact actual_measure_invariance n β a L G

#print axioms actual_action_measurable
#print axioms actual_measure_invariance
#print axioms actual_observable_invariance
#print axioms B1_exact
#print axioms B2_exact
#print axioms B1_B2_exact
#print axioms every_fiber_probability
#print axioms gauge_family_surjective
#print axioms plaquette_family_surjective
#print axioms local_observable_coverage
#print axioms local_gauge_coverage
end ATK.A1ConcreteWilson
