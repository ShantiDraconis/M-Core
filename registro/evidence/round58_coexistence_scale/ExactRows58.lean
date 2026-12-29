import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter
open scoped Topology

namespace Universe00.Foundations
-- Same three constructors, with the original arbitrary I-sort made a parameter
-- so no primitive assumption about its existence or elements is needed.
inductive DeltaSpace (IConst : Type) where
  | ofComplex : ℂ → DeltaSpace IConst
  | ofI : IConst → DeltaSpace IConst
  | ofSum : ℂ → IConst → DeltaSpace IConst
namespace Distinction
variable {IConst : Type}
theorem one_ne_one_implies_inconsistency :
  (DeltaSpace.ofComplex (IConst := IConst) (1 : ℂ) ≠ DeltaSpace.ofComplex 1) → False := by
  intro h
  exact h rfl
theorem one_not_ne_itself :
  ¬(DeltaSpace.ofComplex (IConst := IConst) (1 : ℂ) ≠ DeltaSpace.ofComplex 1) :=
  one_ne_one_implies_inconsistency
#print axioms one_ne_one_implies_inconsistency
#print axioms one_not_ne_itself
end Distinction
end Universe00.Foundations

namespace LRE.YangMills.MassGap
def Λ_QCD : ℝ := 0.2  -- In GeV
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
theorem incompatible_scale : ¬ Λ_QCD = 1.0 := by norm_num [Λ_QCD]
theorem exact_consumer_scale_refuted (h_scale : Λ_QCD = 1.0) : False :=
  incompatible_scale h_scale
theorem phi_tighter : 1.61 < φ ∧ φ < 1.62 := by
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold φ
  constructor
  · nlinarith
  · nlinarith
theorem corrected_symbolic_mass : 0.322 < φ * Λ_QCD ∧ φ * Λ_QCD < 0.324 := by
  have h := phi_tighter
  unfold Λ_QCD
  constructor <;> linarith [h.1,h.2]
#print axioms incompatible_scale
#print axioms exact_consumer_scale_refuted
#print axioms phi_tighter
#print axioms corrected_symbolic_mass
end LRE.YangMills.MassGap

namespace IRScale58
def Original (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ scale₀ : ℝ, ∀ scale ≤ scale₀, C * scale ≥ 1/ε

theorem negative_iff (C : ℝ) : Original C ↔ C < 0 := by
  constructor
  · intro h
    by_contra hn
    have hc : 0 ≤ C := le_of_not_gt hn
    obtain ⟨s, hs⟩ := h 1 (by norm_num)
    have hs' := hs (min s 0) (min_le_left _ _)
    have hprod : C * min s 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (min_le_right _ _)
    norm_num at hs'
    linarith
  · intro hc ε hε
    refine ⟨(1 / ε) / C, ?_⟩
    intro s hs
    have hm := mul_le_mul_of_nonpos_left hs hc.le
    have heq : C * ((1 / ε) / C) = 1 / ε := by
      field_simp [ne_of_lt hc]
    rw [heq] at hm
    exact hm

theorem route_incompatible (C : ℝ) (hbound : 0.1 ≤ C) : ¬ Original C := by
  intro h
  have hc := (negative_iff C).mp h
  linarith

-- Restrict scales to positive numbers, as physically intended. No fixed
-- finite C can create an inverse-scale blowup for all small positive scales.
def PositiveScale (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → C * s ≥ 1/ε
theorem positive_scale_impossible (C : ℝ) : ¬ PositiveScale C := by
  intro h
  obtain ⟨s₀, hs₀, h⟩ := h 1 (by norm_num)
  let s := min s₀ (1 / (|C| + 1))
  have hden : 0 < |C| + 1 := by positivity
  have hs : 0 < s := lt_min hs₀ (one_div_pos.mpr hden)
  have hsle : s ≤ s₀ := min_le_left _ _
  have hsbound : s ≤ 1 / (|C| + 1) := min_le_right _ _
  have hm : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs.le
  have hmul : (|C| + 1) * s ≤ 1 := by
    have h1 := (le_div_iff₀ hden).mp hsbound
    linarith [mul_comm s (|C|+1)]
  have hh := h s hs hsle
  norm_num at hh
  nlinarith

-- Correct inverse-scale mathematical law, with exact witness s₀ = C*ε.
theorem inverse_scale_producer (C : ℝ) (hC : 0 < C) :
    ∀ ε > 0, ∃ s₀ : ℝ, s₀ = C * ε ∧ 0 < s₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → C / s ≥ 1 / ε := by
  intro ε hε
  refine ⟨C * ε, rfl, mul_pos hC hε, ?_⟩
  intro s hs hle
  exact (div_le_div_iff₀ hε hs).2 (by simpa [mul_comm] using hle)

#print axioms inverse_scale_producer
#print axioms negative_iff
#print axioms route_incompatible
#print axioms positive_scale_impossible
end IRScale58

namespace RHPvsNP
structure ZetaZero where
  /-- The complex value of the zero -/
  val : ℂ
  /-- The real part is between 0 and 1 (critical strip) -/
  in_strip : 0 < val.re ∧ val.re < 1
  /-- The imaginary part is positive (we consider pairs) -/
  positive_im : val.im > 0

/-- The critical line Re(s) = 1/2 -/
def criticalLine : Set ℂ := {z : ℂ | z.re = 1/2}

/-- The RH gap operator: Δ_RH(ρ) = Re(ρ) - 1/2 -/
noncomputable def DeltaRH (ρ : ZetaZero) : ℝ := ρ.val.re - 1/2

/-- The Riemann Hypothesis: all non-trivial zeros lie on the critical line -/
def RiemannHypothesis : Prop :=
  ∀ ρ : ZetaZero, DeltaRH ρ = 0


noncomputable def ExplicitFormulaContribution (ρ : ZetaZero) (x : ℝ) : ℂ :=
  -((x : ℂ) ^ ρ.val) / ρ.val
noncomputable def ContributionMagnitude (ρ : ZetaZero) (x : ℝ) : ℝ :=
  ‖ExplicitFormulaContribution ρ x‖
theorem contribution_order (ρ : ZetaZero) (x : ℝ) (hx : x ≥ 2) :
    ContributionMagnitude ρ x = x ^ ρ.val.re / ‖ρ.val‖ := by
  unfold ContributionMagnitude ExplicitFormulaContribution
  rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]

theorem zero_nonzero (ρ : ZetaZero) : ρ.val ≠ 0 := by
  intro h
  have hp := ρ.in_strip.1
  rw [h] at hp
  simp at hp

theorem dominance_iff (ρ₁ ρ₂ : ZetaZero) (y : ℝ) (hy : 2 ≤ y) :
    ContributionMagnitude ρ₁ y < ContributionMagnitude ρ₂ y ↔
      ‖ρ₂.val‖ / ‖ρ₁.val‖ < y ^ (ρ₂.val.re - ρ₁.val.re) := by
  have hyp : 0 < y := by linarith
  have hn1 : 0 < ‖ρ₁.val‖ := norm_pos_iff.mpr (zero_nonzero ρ₁)
  have hn2 : 0 < ‖ρ₂.val‖ := norm_pos_iff.mpr (zero_nonzero ρ₂)
  have hp : 0 < y ^ ρ₁.val.re := Real.rpow_pos_of_pos hyp _
  have he : y ^ ρ₂.val.re = y ^ ρ₁.val.re * y ^ (ρ₂.val.re - ρ₁.val.re) := by
    rw [← Real.rpow_add hyp]; congr 1; ring
  rw [contribution_order ρ₁ y hy, contribution_order ρ₂ y hy,
      div_lt_div_iff₀ hn1 hn2, div_lt_iff₀ hn1, he, mul_assoc]
  exact mul_lt_mul_iff_right₀ hp

#print axioms dominance_iff
theorem off_line_dominates (ρ₁ ρ₂ : ZetaZero)
    (h1 : ρ₁.val.re = 1/2)
    (h2 : ρ₂.val.re > 1/2)
    (_him : ρ₁.val.im = ρ₂.val.im) :
    ∀ x ≥ 2, ∃ X : ℝ, ∀ y ≥ X,
    ContributionMagnitude ρ₂ y > ContributionMagnitude ρ₁ y := by
  intro x hx
  have hd : 0 < ρ₂.val.re - ρ₁.val.re := by linarith
  have hn1 : 0 < ‖ρ₁.val‖ := norm_pos_iff.mpr (zero_nonzero ρ₁)
  have hn2 : 0 < ‖ρ₂.val‖ := norm_pos_iff.mpr (zero_nonzero ρ₂)
  have ht := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hd) (‖ρ₂.val‖ / ‖ρ₁.val‖ + 1)
  obtain ⟨X, hX⟩ := ht
  refine ⟨max 2 X, ?_⟩
  intro y hy
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
  have hyp : 0 < y := by linarith
  have hyX : X ≤ y := le_trans (le_max_right _ _) hy
  have hbig := hX y hyX
  have hp : ‖ρ₂.val‖ / ‖ρ₁.val‖ < y ^ (ρ₂.val.re - ρ₁.val.re) := by linarith
  have hp' := (div_lt_iff₀ hn1).mp hp
  rw [contribution_order ρ₁ y hy2, contribution_order ρ₂ y hy2]
  have hyPow : 0 < y ^ ρ₁.val.re := Real.rpow_pos_of_pos hyp _
  have hm := mul_lt_mul_of_pos_left hp' hyPow
  have hsum : ρ₁.val.re + (ρ₂.val.re - ρ₁.val.re) = ρ₂.val.re := by ring
  have hr : y ^ ρ₁.val.re * y ^ (ρ₂.val.re - ρ₁.val.re) = y ^ ρ₂.val.re := by
    rw [← Real.rpow_add hyp, hsum]
  exact (div_lt_div_iff₀ hn1 hn2).mpr (by nlinarith [mul_assoc (y ^ ρ₁.val.re) (y ^ (ρ₂.val.re - ρ₁.val.re)) ‖ρ₁.val‖])

noncomputable def central : ZetaZero := ⟨⟨1/2,1⟩, by norm_num, by norm_num⟩
noncomputable def exterior : ZetaZero := ⟨⟨3/4,1⟩, by norm_num, by norm_num⟩
theorem model_coexistence :
  central.val.re = 1/2 ∧ exterior.val.re > 1/2 ∧ central.val.im = exterior.val.im := by
  norm_num [central, exterior]
theorem model_RH_false : ¬ RiemannHypothesis := by
  intro h
  have hv := h exterior
  norm_num [DeltaRH, exterior] at hv

#print axioms contribution_order
#print axioms off_line_dominates
#print axioms model_coexistence
#print axioms model_RH_false
end RHPvsNP

