import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set MeasureTheory Filter
open scoped Topology

namespace ContinuityAnalysis59
-- The topology in the historic binder is not used by its implicit Continuous
-- instances. This is the intended, explicitly typed quantification.
theorem continuous_under_some_common_topology {X : Type*} (f : X × X → X) :
    ∃ τ : TopologicalSpace X, @Continuous (X × X) X
      (@instTopologicalSpaceProd X X τ τ) τ f := by
  exact ⟨⊤, continuous_top⟩

theorem no_topology_claim_refuted {X : Type*} (f : X × X → X) :
    ¬ (¬ ∃ τ : TopologicalSpace X, @Continuous (X × X) X
      (@instTopologicalSpaceProd X X τ τ) τ f) :=
  fun h => h (continuous_under_some_common_topology f)

-- Original "piecewise continuous" statement asks global uniform continuity
-- on all nonzero denominators. Refute with numerator displacement δ/2.
theorem extended_division_piecewise_continuous_refuted :
    ¬ (∀ (ε : ℝ), ε > 0 → ∃ (δ : ℝ), δ > 0 ∧
      ∀ (x₁ x₂ y₁ y₂ : ℝ), y₁ ≠ 0 ∧ y₂ ≠ 0 →
        |x₁-x₂| < δ ∧ |y₁-y₂| < δ → |x₁/y₁-x₂/y₂| < ε) := by
  intro h
  obtain ⟨d, hd, H⟩ := h 1 (by norm_num)
  have hq : d/4 ≠ 0 := by positivity
  have hab : |(0:ℝ)-d/2| < d := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity : 0 < d/2)]
    linarith
  have hbad := H 0 (d/2) (d/4) (d/4) ⟨hq,hq⟩ ⟨hab, by simp [hd]⟩
  have heq : d/2 / (d/4) = 2 := by field_simp [ne_of_gt hd] <;> norm_num
  rw [zero_div, heq] at hbad
  norm_num at hbad


-- Scope correction: the limit L must be bound over BOTH conjuncts.
theorem limits_dont_determine_point_value :
  ∃ (f : ℝ → ℝ) (a L : ℝ),
    (∀ (ε : ℝ), ε > 0 → ∃ (δ : ℝ), δ > 0 ∧
      ∀ (x : ℝ), 0 < |x - a| ∧ |x - a| < δ → |f x - L| < ε) ∧
    f a ≠ L := by
  classical
  refine ⟨fun x => if x = 0 then 1 else x, 0, 0, ?_, by norm_num⟩
  intro e he
  refine ⟨e, he, ?_⟩
  intro x hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  simpa [hn] using hx.2

#print axioms continuous_under_some_common_topology
#print axioms no_topology_claim_refuted
#print axioms extended_division_piecewise_continuous_refuted
#print axioms limits_dont_determine_point_value
end ContinuityAnalysis59

namespace NSCoexistence59
noncomputable def I (t : ℝ) : ℝ := if t < 1 then 2 - t else 2
theorem never_one : ∀ t, I t ≠ 1 := by
  intro t
  unfold I
  split <;> linarith

theorem arbitrarily_close_from_left :
    ∀ ε : ℝ, ε > 0 → ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ |I t - 1| < ε := by
  intro e he
  let d := min (e/2) (1/2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hde : d ≤ e/2 := min_le_left _ _
  have hd1 : d ≤ 1/2 := min_le_right _ _
  have ht : 1-d < 1 := by linarith
  refine ⟨1-d, by linarith, ht, ?_⟩
  rw [I, if_pos ht]
  have hh : 2 - (1-d) - 1 = d := by ring
  rw [hh, abs_of_pos hd]
  linarith

theorem original_noncollision_does_not_exclude_proximity :
    ∃ f : ℝ → ℝ, (∀ t, f t ≠ 1) ∧
      (∀ ε > 0, ∃ t < (1:ℝ), |f t - 1| < ε) := by
  refine ⟨I, never_one, ?_⟩
  intro e he
  obtain ⟨t,_,ht,h⟩ := arbitrarily_close_from_left e he
  exact ⟨t,ht,h⟩

theorem corrected_uniform_gap (f : ℝ → ℝ) (T : ℝ)
    (h : ∃ δ > 0, ∀ t < T, δ ≤ |f t-1|) :
    ¬ (∀ ε > 0, ∃ t < T, |f t-1| < ε) := by
  intro hclose
  obtain ⟨d,hd,hbound⟩ := h
  obtain ⟨t,ht,hlt⟩ := hclose d hd
  exact (not_lt_of_ge (hbound t ht)) hlt

-- Exact logical form of the historical collapse axiom and both consumers,
-- with its axiomatically defined blowup_enstrophy treated as a predicate B.
def CollapseLaw (f : ℝ → ℝ) (B : ℝ → Prop) : Prop :=
  ∀ T : ℝ, B T → ∀ ε > 0, ∃ t < T, |f t - 1| < ε
def NoBlowup (B : ℝ → Prop) : Prop := ¬ ∃ T, B T
def B : ℝ → Prop := fun T => T = 1
theorem model_collapse : CollapseLaw I B := by
  intro T hT e he
  change T = 1 at hT
  subst T
  obtain ⟨t,_,ht,h⟩ := arbitrarily_close_from_left e he
  exact ⟨t,ht,h⟩
theorem model_no_blowup_false : ¬ NoBlowup B := by
  intro h
  exact h ⟨1,rfl⟩
theorem collapse_contrapositive_route_refuted :
    ¬ (∀ (f : ℝ → ℝ) (P : ℝ → Prop), CollapseLaw f P →
      (∀ t, f t ≠ 1) → NoBlowup P) := by
  intro h
  exact model_no_blowup_false (h I B model_collapse never_one)
theorem NS_no_blowup_if_I_ne_1_route_refuted :
    ¬ (∀ (f : ℝ → ℝ) (P : ℝ → Prop), CollapseLaw f P →
      (∀ t, t ≥ 0 → f t ≠ 1) → NoBlowup P) := by
  intro h
  exact model_no_blowup_false (h I B model_collapse (fun t _ => never_one t))
theorem corrected_collapse_contrapositive (f : ℝ → ℝ) (P : ℝ → Prop)
    (hC : CollapseLaw f P)
    (hgap : ∀ T : ℝ, ∃ δ > 0, ∀ t < T, δ ≤ |f t-1|) : NoBlowup P := by
  rintro ⟨T,hT⟩
  exact corrected_uniform_gap f T (hgap T) (hC T hT)

#print axioms model_collapse
#print axioms model_no_blowup_false
#print axioms collapse_contrapositive_route_refuted
#print axioms NS_no_blowup_if_I_ne_1_route_refuted
#print axioms corrected_collapse_contrapositive
#print axioms never_one
#print axioms arbitrarily_close_from_left
#print axioms original_noncollision_does_not_exclude_proximity
#print axioms corrected_uniform_gap
end NSCoexistence59

namespace RFEnergy59
open Complex
def CriticalStrip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
def CriticalLine : Set ℂ := {s | s.re = 1/2}
noncomputable def NonTrivialZeros (xi : ℂ → ℂ) : Set ℂ :=
  {s ∈ CriticalStrip | xi s = 0}
def RiemannHypothesis (xi : ℂ → ℂ) : Prop := NonTrivialZeros xi ⊆ CriticalLine
noncomputable def weight (T t : ℝ) : ℝ := Real.exp (-(t/T)^2)
noncomputable def LocalPotential (xi : ℂ → ℂ) (T σ t : ℝ) : ℝ :=
  weight T t * Complex.normSq (xi (σ + t * Complex.I))
noncomputable def EnergyFunctional (xi : ℂ → ℂ) (T σ : ℝ) : ℝ :=
  ∫ t : ℝ, LocalPotential xi T σ t
noncomputable def EnergySet (xi : ℂ → ℂ) (T : ℝ) : Set ℝ :=
  {E : ℝ | ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ E = EnergyFunctional xi T σ}
noncomputable def MinEnergy (xi : ℂ → ℂ) (T : ℝ) : ℝ := sInf (EnergySet xi T)
noncomputable def GlobalMinima (xi : ℂ → ℂ) (T : ℝ) : Set ℝ :=
  {σ : ℝ | 0 < σ ∧ σ < 1 ∧ EnergyFunctional xi T σ = MinEnergy xi T}
noncomputable def modelXi (s : ℂ) : ℂ := if s = (1/2:ℂ) then 0 else 1
theorem model_functional_eq (s : ℂ) : modelXi s = modelXi (1-s) := by
  have he : 1-s = (1/2:ℂ) ↔ s = (1/2:ℂ) := by constructor <;> intro h <;> linear_combination -h
  simp only [modelXi,he]
theorem model_zero_iff (s : ℂ) : s ∈ NonTrivialZeros modelXi ↔ s = (1/2:ℂ) := by
  constructor
  · intro hs
    have hz := hs.2
    by_contra h
    rw [modelXi, if_neg h] at hz
    exact one_ne_zero hz
  · rintro rfl
    norm_num [NonTrivialZeros, CriticalStrip, modelXi]
theorem model_has_zero : (NonTrivialZeros modelXi).Nonempty :=
  ⟨1/2, (model_zero_iff _).2 rfl⟩
theorem model_RH : RiemannHypothesis modelXi := by
  intro s hs
  rw [(model_zero_iff _).1 hs]
  norm_num [CriticalLine]

theorem model_energy_constant (T σ : ℝ) :
    EnergyFunctional modelXi T σ = ∫ t : ℝ, weight T t := by
  unfold EnergyFunctional
  apply integral_congr_ae
  filter_upwards [((volume : Measure ℝ).ae_ne (0:ℝ))] with t ht
  have hne : ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ (1/2:ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact ht hi
  rw [LocalPotential, modelXi, if_neg hne]
  simp

theorem model_energySet (T : ℝ) :
    EnergySet modelXi T = {∫ t : ℝ, weight T t} := by
  ext E
  constructor
  · rintro ⟨σ,_,_,h⟩
    rw [h,model_energy_constant]
    exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff] at h
    exact ⟨1/2, by norm_num, by norm_num, h.trans (model_energy_constant T (1/2)).symm⟩
theorem model_minima (T : ℝ) : GlobalMinima modelXi T = Ioo 0 1 := by
  ext σ
  simp [GlobalMinima, MinEnergy, model_energySet, model_energy_constant]

-- Countermodel to RF1's three listed hypotheses, with a NONEMPTY zero set,
-- preserving the original actual integral and the functional symmetry.
theorem RF1_route_countermodel (T : ℝ) :
    (∀ σ, 0 < σ → σ < 1 → EnergyFunctional modelXi T σ = EnergyFunctional modelXi T (1-σ)) ∧
    (∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ < 1 ∧ σ₀ ≠ 1/2 ∧
      EnergyFunctional modelXi T σ₀ ≤ EnergyFunctional modelXi T (1/2)) ∧
    (∀ ρ : ℂ, ρ ∈ NonTrivialZeros modelXi → ρ.re ∈ GlobalMinima modelXi T) ∧
    RiemannHypothesis modelXi := by
  refine ⟨?_,?_,?_,model_RH⟩
  · intro σ _ _
    rw [model_energy_constant, model_energy_constant]
  · refine ⟨3/4,by norm_num,by norm_num,by norm_num,?_⟩
    rw [model_energy_constant, model_energy_constant]
  · intro ρ hρ
    rw [(model_zero_iff _).1 hρ,model_minima]
    norm_num

theorem Law4_route_countermodel (T : ℝ) :
    (∀ ρ : ℂ, ρ ∈ NonTrivialZeros modelXi → ρ.re ∈ GlobalMinima modelXi T) ∧
      GlobalMinima modelXi T ≠ {1/2} ∧ RiemannHypothesis modelXi := by
  refine ⟨(RF1_route_countermodel T).2.2.1,?_,model_RH⟩
  intro h
  have hm : (3/4:ℝ) ∈ GlobalMinima modelXi T := by rw [model_minima]; norm_num
  rw [h] at hm
  norm_num at hm

theorem corrected_reverse_bridge (xi : ℂ → ℂ) (T : ℝ)
    (hreverse : ∀ σ ∈ GlobalMinima xi T,
      ∃ ρ ∈ NonTrivialZeros xi, ρ.re = σ)
    (hex : ∃ σ ∈ GlobalMinima xi T, σ ≠ 1/2) :
    ¬ RiemannHypothesis xi := by
  intro hRH
  obtain ⟨σ,hs,hneq⟩ := hex
  obtain ⟨ρ,hρ,heq⟩ := hreverse σ hs
  have hline : ρ.re = 1/2 := hRH hρ
  exact hneq (heq.symm.trans hline)

theorem genuine_energy_nonneg (xi : ℂ → ℂ) (T σ : ℝ) :
    0 ≤ EnergyFunctional xi T σ := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (Real.exp_nonneg _) (Complex.normSq_nonneg _)

theorem strict_refutation_of_existing_zero (xi : ℂ → ℂ) (T : ℝ)
    (hzero : (NonTrivialZeros xi).Nonempty)
    (h_strict : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ ≠ 1/2 ∧
      EnergyFunctional xi T σ < EnergyFunctional xi T (1/2))
    (h_link : ∀ ρ : ℂ, ρ ∈ NonTrivialZeros xi →
      EnergyFunctional xi T ρ.re = MinEnergy xi T) :
    ¬ RiemannHypothesis xi := by
  intro hRH
  obtain ⟨σ,hp,hl,_,hst⟩ := h_strict
  obtain ⟨ρ,hρ⟩ := hzero
  have hline : ρ.re = 1/2 := hRH hρ
  have hbb : BddBelow (EnergySet xi T) := ⟨0, by
    rintro E ⟨a,_,_,rfl⟩
    exact genuine_energy_nonneg xi T a⟩
  have hmin : MinEnergy xi T ≤ EnergyFunctional xi T σ :=
    csInf_le hbb ⟨σ,hp,hl,rfl⟩
  have hh := h_link ρ hρ
  rw [hline] at hh
  linarith

theorem curvature_refutation_of_existing_zero (xi : ℂ → ℂ) (K : ℝ → ℝ)
    (hzero : (NonTrivialZeros xi).Nonempty)
    (hc : K (1/2) ≤ 0)
    (hz : ∀ ρ : ℂ, ρ ∈ NonTrivialZeros xi → K ρ.re > 0) :
    ¬ RiemannHypothesis xi := by
  intro hRH
  obtain ⟨ρ,hρ⟩ := hzero
  have hline : ρ.re = 1/2 := hRH hρ
  have h := hz ρ hρ
  rw [hline] at h
  linarith

#print axioms genuine_energy_nonneg
#print axioms strict_refutation_of_existing_zero
#print axioms curvature_refutation_of_existing_zero
#print axioms model_functional_eq
#print axioms model_zero_iff
#print axioms model_has_zero
#print axioms model_RH
#print axioms model_energy_constant
#print axioms model_energySet
#print axioms model_minima
#print axioms RF1_route_countermodel
#print axioms Law4_route_countermodel
#print axioms corrected_reverse_bridge
end RFEnergy59
