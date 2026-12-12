import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Layers and finite descent for the seven-problem hypergraph

A subset is only a possible intersection. Its cardinality does not establish
an implication. Strict progress of the actual residual set is a separate
hypothesis, stronger than antitonicity.
-/

namespace ATK.HypergraphTermination

def layer (r : ℕ) : Finset (Finset (Fin 7)) :=
  (Finset.univ : Finset (Fin 7)).powersetCard r

theorem layer_card (r : ℕ) : (layer r).card = Nat.choose 7 r := by
  simp [layer, Finset.card_powersetCard]

theorem layer_counts :
    (List.range' 1 7).map (fun r => (layer r).card) = [7, 21, 35, 35, 21, 7, 1] := by
  simp only [layer_card]
  decide

theorem mem_layer_iff {r : ℕ} (hr : 0 < r) {s : Finset (Fin 7)} :
    s ∈ layer r ↔
      s ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅ ∧ s.card = r := by
  rw [layer, Finset.mem_powersetCard, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨⟨?_, hs⟩, hc⟩
    rintro rfl
    simp at hc
    omega
  · rintro ⟨⟨_, hs⟩, hc⟩
    exact ⟨hs, hc⟩

/-- If every nonempty residual set strictly decreases, it is empty after at
    most as many steps as there were initial unresolved obligations. -/
theorem empty_at_initial_card {I : Type*} (K : ℕ → Finset I)
    (nested : ∀ n, K (n + 1) ⊆ K n)
    (progress : ∀ n, K n ≠ ∅ → K (n + 1) ⊂ K n) :
    K (K 0).card = ∅ := by
  have steps (n : ℕ) : K n ≠ ∅ → (K n).card + n ≤ (K 0).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hp : K n ≠ ∅ := by
        intro hz
        apply hn
        exact Finset.subset_empty.mp (hz ▸ nested n)
      have hnlt := Finset.card_lt_card (progress n hp)
      have hprev := ih hp
      omega
  by_contra h
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hsteps := steps (K 0).card h
  omega

/-- Monotonicity alone cannot certify eventual closure. -/
theorem monotone_can_stall :
    ∃ K : ℕ → Finset Unit, (∀ n, K (n + 1) ⊆ K n) ∧ ∀ n, K n ≠ ∅ := by
  refine ⟨fun _ => {()}, fun _ => Finset.Subset.refl _, fun _ => ?_⟩
  simp

/-- One new item inside the remaining universe makes the residual shrink strictly. -/
theorem strict_residual_of_new {I : Type*} [DecidableEq I] {U C D : Finset I} (h : C ⊆ D)
    {i : I} (hi : i ∈ U) (hc : i ∉ C) (hd : i ∈ D) :
    U \ D ⊂ U \ C := by
  have hsub : U \ D ⊆ U \ C :=
    fun _ hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hc' => (Finset.mem_sdiff.mp hx).2 (h hc')⟩
  apply (Finset.ssubset_iff_of_subset hsub).2
  exact ⟨i, Finset.mem_sdiff.mpr ⟨hi, hc⟩, fun h' => (Finset.mem_sdiff.mp h').2 hd⟩

/-- From sound accumulated evidence and a genuinely new discharge whenever
    anything remains, all the required propositions follow. -/
theorem all_proved_of_strict_evidence {I : Type*} [DecidableEq I]
    (U : Finset I) (C : ℕ → Finset I) (P : I → Prop)
    (sound : ∀ n i, i ∈ C n → P i)
    (nested : ∀ n, C n ⊆ C (n + 1))
    (advance : ∀ n, U \ C n ≠ ∅ → ∃ i ∈ U \ C n, i ∈ C (n + 1)) :
    ∀ i ∈ U, P i := by
  let K (n : ℕ) := U \ C n
  have hn (n : ℕ) : K (n + 1) ⊆ K n := by
    intro x hx
    have h := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨h.1, fun h' => h.2 (nested n h')⟩
  have hp (n : ℕ) (h : K n ≠ ∅) : K (n + 1) ⊂ K n := by
    obtain ⟨i, hi, hi'⟩ := advance n h
    obtain ⟨hiU, hiC⟩ := Finset.mem_sdiff.mp hi
    exact strict_residual_of_new (nested n) hiU hiC hi'
  have h := empty_at_initial_card K hn hp
  intro i hi
  apply sound (K 0).card i
  by_contra hnot
  have hm : i ∈ K (K 0).card := Finset.mem_sdiff.mpr ⟨hi, hnot⟩
  rw [h] at hm
  exact Finset.notMem_empty i hm

end ATK.HypergraphTermination

#print axioms ATK.HypergraphTermination.layer_card
#print axioms ATK.HypergraphTermination.layer_counts
#print axioms ATK.HypergraphTermination.mem_layer_iff
#print axioms ATK.HypergraphTermination.empty_at_initial_card
#print axioms ATK.HypergraphTermination.monotone_can_stall
#print axioms ATK.HypergraphTermination.strict_residual_of_new
#print axioms ATK.HypergraphTermination.all_proved_of_strict_evidence
