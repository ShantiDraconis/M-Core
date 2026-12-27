import ATK.ReflectedZeroField
import ATK.ZeroClasses.LagariasHadamard
import ATK.XiAnalitica

open Complex ComplexConjugate Filter Topology Set
namespace ATK.ReflectedZeroFieldXi

open ATK.BaseRiemannXi ATK.ReflectedZeroField
open ATK.ZeroClasses.Canonico ATK.ZeroClasses.Hadamard ATK.ZeroClasses.LagariasHadamard

/-- The actual global horizontal field of xi, counting every nontrivial zero with multiplicity.
    No RH hypothesis: the reflection cancels the affine Hadamard constant exactly. -/
theorem xi_pair_sum {s : ℂ} (hs : riemannXi s ≠ 0) :
    Summable (fun q : ZM => pairField (s.re-1/2) ((rZ q).re-1/2) (s.im-(rZ q).im)) ∧
      2*xiHorizontal s =
        ∑' q : ZM, pairField (s.re-1/2) ((rZ q).re-1/2) (s.im-(rZ q).im) := by
  obtain ⟨A,B,hAB⟩ := xi_hadamard
  have hw : riemannXi (1-conj s) ≠ 0 := by
    rw [riemannXi_one_sub, riemannXi_conj]
    exact (map_ne_zero _).mpr hs
  exact xi_pair_sum_of_representation rZ B.re s (summable_re s) (summable_re (1-conj s))
    (Lg_eq hAB hs) (Lg_eq hAB hw)

/-- A kernel-verified positive global sum is exactly the remaining sign criterion.
    The backward direction uses the published Lagarias-Hadamard proof under RH. -/
theorem positive_pair_sum_iff_RH :
    (∀ s : ℂ, 1/2 < s.re → riemannXi s ≠ 0 →
      0 < ∑' q : ZM, pairField (s.re-1/2) ((rZ q).re-1/2) (s.im-(rZ q).im)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply ATK.XiAnalitica.rh_de_sinal
    intro s hs hξ
    change riemannXi s ≠ 0 at hξ
    change 0 < xiHorizontal s
    have hsum := (xi_pair_sum hξ).2
    have hp := h s hs hξ
    linarith
  · intro hRH s hs hξ
    rw [← (xi_pair_sum hξ).2]
    have hp : 0 < xiHorizontal s := Lg_pos hRH hs hξ
    linarith

noncomputable def fieldTerm (s : ℂ) (q : ZM) : ℝ :=
  pairField (s.re-1/2) ((rZ q).re-1/2) (s.im-(rZ q).im)

noncomputable def positiveBudget (s : ℂ) : ℝ :=
  ∑' q : ZM, (|fieldTerm s q| + fieldTerm s q)/2

noncomputable def negativeBudget (s : ℂ) : ℝ :=
  ∑' q : ZM, (|fieldTerm s q| - fieldTerm s q)/2

/-- Exact separation of all positive and negative horizontal contributions, with
    absolute summability of both parts, at every nonzero value of xi. -/
theorem xi_budget_identity {s : ℂ} (hξ : riemannXi s ≠ 0) :
    0 ≤ positiveBudget s ∧ 0 ≤ negativeBudget s ∧
    2*xiHorizontal s = positiveBudget s - negativeBudget s := by
  have hf : Summable (fieldTerm s) := (xi_pair_sum hξ).1
  have hP := (hf.abs.add hf).div_const 2
  have hN := (hf.abs.sub hf).div_const 2
  refine ⟨tsum_nonneg (fun q => by
    have := neg_abs_le (fieldTerm s q)
    linarith), tsum_nonneg (fun q => by
    have := le_abs_self (fieldTerm s q)
    linarith), ?_⟩
  unfold positiveBudget negativeBudget
  rw [← hP.tsum_sub hN, (xi_pair_sum hξ).2]
  apply tsum_congr
  intro q
  change fieldTerm s q = (|fieldTerm s q|+fieldTerm s q)/2 -
    (|fieldTerm s q|-fieldTerm s q)/2
  ring

/-- Exact global competition criterion, equivalent to RH, not an unconditional dominance claim. -/
theorem budget_dominance_iff_RH :
    (∀ s : ℂ, 1/2 < s.re → riemannXi s ≠ 0 →
      negativeBudget s < positiveBudget s) ↔ RiemannHypothesis := by
  rw [← positive_pair_sum_iff_RH]
  constructor
  · intro h s hs hξ
    have hh := (xi_budget_identity hξ).2.2
    have he := (xi_pair_sum hξ).2
    have hp := h s hs hξ
    linarith
  · intro h s hs hξ
    have hh := (xi_budget_identity hξ).2.2
    have he := (xi_pair_sum hξ).2
    have hp := h s hs hξ
    linarith

end ATK.ReflectedZeroFieldXi
#print axioms ATK.ReflectedZeroFieldXi.xi_pair_sum

#print axioms ATK.ReflectedZeroFieldXi.positive_pair_sum_iff_RH

#print axioms ATK.ReflectedZeroFieldXi.xi_budget_identity
#print axioms ATK.ReflectedZeroFieldXi.budget_dominance_iff_RH
