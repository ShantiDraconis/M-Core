import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ATK.OmegaClasses
structure EspectroFinito where
  S : Finset ℝ
  zero_mem : (0 : ℝ) ∈ S

namespace EspectroFinito

/-- Gap: ínfimo dos elementos positivos (0 se não houver). -/
noncomputable def gap (σ : EspectroFinito) : ℝ :=
  if h : (σ.S.filter (fun x => 0 < x)).Nonempty then (σ.S.filter (fun x => 0 < x)).min' h else 0

/-- Soma direta: união dos espectros. -/
noncomputable def somaDireta (σ τ : EspectroFinito) : EspectroFinito :=
  ⟨σ.S ∪ τ.S, Finset.mem_union_left _ σ.zero_mem⟩

/-- O gap da soma direta é o menor dos gaps (quando ambos têm parte positiva). -/
theorem gap_somaDireta (σ τ : EspectroFinito)
    (hσ : (σ.S.filter (fun x => 0 < x)).Nonempty)
    (hτ : (τ.S.filter (fun x => 0 < x)).Nonempty) :
    (σ.somaDireta τ).gap = min σ.gap τ.gap := by
  classical
  have key : (σ.somaDireta τ).S.filter (fun x => 0 < x)
      = σ.S.filter (fun x => 0 < x) ∪ τ.S.filter (fun x => 0 < x) := by
    simp only [somaDireta]; exact Finset.filter_union _ _ _
  have hu : ((σ.somaDireta τ).S.filter (fun x => 0 < x)).Nonempty := by
    rw [key]; exact hσ.mono Finset.subset_union_left
  rw [gap, gap, gap, dif_pos hσ, dif_pos hτ, dif_pos hu]
  apply le_antisymm
  · apply le_min
    · apply Finset.min'_subset hσ; rw [key]; exact Finset.subset_union_left
    · apply Finset.min'_subset hτ; rw [key]; exact Finset.subset_union_right
  · apply Finset.le_min'
    intro y hy
    rw [key] at hy
    rcases Finset.mem_union.mp hy with h | h
    · exact (min_le_left _ _).trans (Finset.min'_le _ _ h)
    · exact (min_le_right _ _).trans (Finset.min'_le _ _ h)


theorem gap_pos_iff (σ : EspectroFinito) :
    0 < σ.gap ↔ (σ.S.filter (fun x => 0 < x)).Nonempty := by
  classical
  by_cases h : (σ.S.filter (fun x => 0 < x)).Nonempty
  · rw [gap, dif_pos h]
    exact iff_of_true (Finset.mem_filter.mp (Finset.min'_mem _ h)).2 h
  · simp [gap,h]

theorem gap_somaDireta_full (σ τ : EspectroFinito) :
    (σ.somaDireta τ).gap =
      if σ.gap = 0 then τ.gap else if τ.gap = 0 then σ.gap else min σ.gap τ.gap := by
  classical
  have key : (σ.somaDireta τ).S.filter (fun x => 0 < x) =
      σ.S.filter (fun x => 0 < x) ∪ τ.S.filter (fun x => 0 < x) := by
    simp only [somaDireta]; exact Finset.filter_union _ _ _
  by_cases hs : (σ.S.filter (fun x => 0 < x)).Nonempty
  · have hsne := ne_of_gt ((gap_pos_iff σ).2 hs)
    by_cases ht : (τ.S.filter (fun x => 0 < x)).Nonempty
    · have htne := ne_of_gt ((gap_pos_iff τ).2 ht)
      rw [if_neg hsne, if_neg htne, gap_somaDireta σ τ hs ht]
    · have ht0 : τ.gap = 0 := by simp [gap,ht]
      have hte : τ.S.filter (fun x => 0 < x) = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [if_neg hsne, if_pos ht0, gap, gap, key, hte, Finset.union_empty]
  · have hs0 : σ.gap = 0 := by simp [gap,hs]
    have hse : σ.S.filter (fun x => 0 < x) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [if_pos hs0, gap, gap, key, hse, Finset.empty_union]

end EspectroFinito
end ATK.OmegaClasses
#print axioms ATK.OmegaClasses.EspectroFinito.gap_somaDireta
#print axioms ATK.OmegaClasses.EspectroFinito.gap_pos_iff
#print axioms ATK.OmegaClasses.EspectroFinito.gap_somaDireta_full

