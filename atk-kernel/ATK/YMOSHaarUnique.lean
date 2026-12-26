import ATK.YMOSPermutationFromLimit
import Mathlib.MeasureTheory.Group.Prod

/-! Probability Haar input is unique for the actual measurable matrix subgroup.
No existence of a continuum Yang–Mills theory is asserted. -/
open MeasureTheory
open scoped BigOperators
namespace ATK.YMOS
set_option maxHeartbeats 1200000

private def asMatrix {N : ℕ} {G : Subgroup (UN N)} (x : G) : Matrix (Fin N) (Fin N) ℂ :=
  ((x : UN N) : Matrix (Fin N) (Fin N) ℂ)

private theorem measurable_asMatrix {N : ℕ} (G : Subgroup (UN N)) :
    Measurable (asMatrix (G := G)) :=
  measurable_subtype_coe.comp measurable_subtype_coe

/-- Matrix multiplication is Borel measurable on the actual subgroup. -/
theorem subgroup_measurable_mul {N : ℕ} (G : Subgroup (UN N)) : MeasurableMul₂ G := by
  constructor
  have h₁ : Measurable (fun p : G × G => asMatrix p.1) :=
    (measurable_asMatrix G).comp measurable_fst
  have h₂ : Measurable (fun p : G × G => asMatrix p.2) :=
    (measurable_asMatrix G).comp measurable_snd
  have hm : Measurable (fun p : G × G => asMatrix p.1 * asMatrix p.2) := by
    apply Measurable.of_eval_matrix
    intro i k
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      (h₁.eval_matrix (i := i) (j := j)).mul (h₂.eval_matrix (i := j) (j := k))
  exact hm.subtype_mk.subtype_mk

/-- Inversion is conjugate transpose in a unitary matrix subgroup. -/
theorem subgroup_measurable_inv {N : ℕ} (G : Subgroup (UN N)) : MeasurableInv G := by
  constructor
  have hm : Measurable (fun x : G => star (asMatrix x)) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.star_apply]
    exact Complex.continuous_conj.measurable.comp ((measurable_asMatrix G).eval_matrix (i := j) (j := i))
  exact hm.subtype_mk.subtype_mk

/-- Any two left-invariant probability measures on the actual group coincide. -/
theorem probability_haar_unique {N : ℕ} (G : Subgroup (UN N)) (μ ν : Measure G)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hiμ : μ.IsMulLeftInvariant) (hiν : ν.IsMulLeftInvariant) : μ = ν := by
  letI := hμ
  letI := hν
  letI := hiμ
  letI := hiν
  letI := subgroup_measurable_mul G
  letI := subgroup_measurable_inv G
  have he := measure_eq_div_smul (s := Set.univ) μ ν (by simp) (by simp)
  simpa using he

/-- One invariant probability measure per group suffices whenever the original
quantification is nonempty. The guard preserves exactly the original scope. -/
def YM_OS_OneHaar : Prop :=
  ∀ (N : ℕ) (G : Subgroup (UN N)), CompactoSimples G →
    (∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant) →
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧
      ∃ W : Schwinger, LimiteContinuo μ W ∧ OS1 W ∧ OS2 W ∧ NaoGaussiana W ∧
        ∃ Δ : ℝ, 0 < Δ ∧ GapEuclidiano W Δ

theorem ym_semOS3_iff_oneHaar : YM_OS_SemOS3 ↔ YM_OS_OneHaar := by
  constructor
  · intro h N G hG hne
    obtain ⟨μ, hp, hi⟩ := hne
    exact ⟨μ, hp, hi, h N G hG μ hp hi⟩
  · intro h N G hG μ hp hi
    obtain ⟨ν, hν, hiν, W, hL, h1, h2, hng, hgap⟩ := h N G hG ⟨μ, hp, hi⟩
    have he := probability_haar_unique G μ ν hp hν hi hiν
    subst ν
    exact ⟨W, hL, h1, h2, hng, hgap⟩

theorem ym_os_iff_oneHaar : YM_OS ↔ YM_OS_OneHaar :=
  ym_os_iff_semOS3.trans ym_semOS3_iff_oneHaar

end ATK.YMOS
#print axioms ATK.YMOS.subgroup_measurable_mul
#print axioms ATK.YMOS.subgroup_measurable_inv
#print axioms ATK.YMOS.probability_haar_unique

#print axioms ATK.YMOS.ym_semOS3_iff_oneHaar
#print axioms ATK.YMOS.ym_os_iff_oneHaar
