import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
namespace ATK.DBNOrderReduction
open Set
def Upward (S : Set ℝ) : Prop := ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S

theorem unbounded_upward_univ (S : Set ℝ) (hup : Upward S)
    (hb : ¬ BddBelow S) : S = univ := by
  ext t
  simp only [mem_univ, iff_true]
  by_contra h
  apply hb
  refine ⟨t,fun s hs => ?_⟩
  by_contra hn
  exact h (hup s hs t (le_of_lt (lt_of_not_ge hn)))

-- Forward direction does not require nonemptiness/closedness/upward closure.
theorem inf_le_zero_of_zero_mem (S : Set ℝ) (h : (0 : ℝ) ∈ S) :
    sInf S ≤ 0 := by
  by_cases hb : BddBelow S
  · exact csInf_le hb h
  · rw [Real.sInf_of_not_bddBelow hb]

-- BddBelow is unnecessary even for the backwards direction if upward closure holds.
theorem zero_mem_iff_inf_le_zero (S : Set ℝ) (hne : S.Nonempty)
    (hcl : IsClosed S) (hup : Upward S) :
    (0 : ℝ) ∈ S ↔ sInf S ≤ 0 := by
  constructor
  · exact inf_le_zero_of_zero_mem S
  · intro hΛ
    by_cases hb : BddBelow S
    · exact hup _ (hcl.csInf_mem hne hb) 0 hΛ
    · rw [unbounded_upward_univ S hup hb]
      exact mem_univ _

theorem zero_mem_iff_nonempty_and_inf_le_zero (S : Set ℝ) (hcl : IsClosed S)
    (hup : Upward S) : (0 : ℝ) ∈ S ↔ S.Nonempty ∧ sInf S ≤ 0 := by
  constructor
  · intro h; exact ⟨⟨0,h⟩,inf_le_zero_of_zero_mem S h⟩
  · rintro ⟨hne,hΛ⟩
    exact (zero_mem_iff_inf_le_zero S hne hcl hup).mpr hΛ

theorem rh_iff_inf_le_zero (S : Set ℝ) (RH : Prop) (hRH : RH ↔ (0 : ℝ) ∈ S)
    (hne : S.Nonempty) (hcl : IsClosed S) (hup : Upward S) :
    RH ↔ sInf S ≤ 0 := hRH.trans (zero_mem_iff_inf_le_zero S hne hcl hup)

theorem nonempty_is_necessary : ∃ S : Set ℝ, IsClosed S ∧ Upward S ∧ sInf S ≤ 0 ∧
    (0 : ℝ) ∉ S := by
  refine ⟨∅,isClosed_empty, ?_, ?_, by simp⟩
  · intro s hs; exact False.elim (by simpa using hs)
  · rw [Real.sInf_empty]

#print axioms unbounded_upward_univ
#print axioms inf_le_zero_of_zero_mem
#print axioms zero_mem_iff_inf_le_zero
#print axioms zero_mem_iff_nonempty_and_inf_le_zero
#print axioms rh_iff_inf_le_zero
#print axioms nonempty_is_necessary
end ATK.DBNOrderReduction
