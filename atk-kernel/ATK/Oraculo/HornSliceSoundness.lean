import ATK.Oraculo.HornMinimality

/-! Proof that backward restriction and removal of already derivable facts
preserve finite Horn generation; no mathematical truth is asserted about
the labels of an extracted source graph. -/
namespace ATK.Oraculo.HornMinimality
variable {α : Type*} [DecidableEq α]

theorem backward_slice_lower_transfer
    {full reduced : List (Rule α)} {facts seeds targets base need : Finset α}
    (hf : facts ⊆ base) (hs : seeds ⊆ need) (ht : targets ⊆ need)
    (hdis : Disjoint base need)
    (hRules : ∀ r ∈ full, r.2 ∈ need →
      (r.1 \ base, r.2) ∈ reduced ∧ r.1 \ base ⊆ need)
    (hfull : Generates full facts seeds targets) :
    Generates reduced ∅ seeds targets := by
  intro V hC _ hS t ht'
  let W : α → Prop := fun a => a ∈ base ∨ a ∉ need ∨ V a
  have hCW : Closed full W := by
    intro r hr hp
    by_cases hn : r.2 ∈ need
    · right
      right
      obtain ⟨hr', hne⟩ := hRules r hr hn
      apply hC (r.1 \ base, r.2) hr'
      intro a ha
      have hmem : a ∈ r.1 := (Finset.mem_sdiff.mp ha).1
      have hnot : a ∉ base := (Finset.mem_sdiff.mp ha).2
      have hneed : a ∈ need := hne ha
      rcases hp a hmem with h | h | h
      · exact (hnot h).elim
      · exact (h hneed).elim
      · exact h
    · exact Or.inr (Or.inl hn)
  have hF : ∀ a ∈ facts, W a := fun a ha => Or.inl (hf ha)
  have hSW : ∀ a ∈ seeds, W a := fun a ha => Or.inr (Or.inr (hS a ha))
  have hw := hfull W hCW hF hSW t ht'
  rcases hw with hb | hn | hv
  · exact (Finset.disjoint_left.mp hdis hb (ht ht')).elim
  · exact (hn (ht ht')).elim
  · exact hv

theorem backward_slice_upper_transfer
    {full reduced : List (Rule α)} {facts seeds targets base : Finset α}
    (hBase : Generates full facts ∅ base)
    (hRules : ∀ r ∈ reduced, ∃ q ∈ full, r = (q.1 \ base, q.2))
    (hred : Generates reduced ∅ seeds targets) :
    Generates full facts seeds targets := by
  intro V hC hF hS
  have hb : ∀ a ∈ base, V a := hBase V hC hF (by simp)
  have hCR : Closed reduced V := by
    intro r hr hp
    obtain ⟨q, hq, he⟩ := hRules r hr
    subst r
    apply hC q hq
    intro a ha
    by_cases h : a ∈ base
    · exact hb a h
    · exact hp a (Finset.mem_sdiff.mpr ⟨ha, h⟩)
  exact hred V hCR (by simp) hS

theorem backward_slice_generation_iff
    {full reduced : List (Rule α)} {facts seeds targets base need : Finset α}
    (hf : facts ⊆ base) (hs : seeds ⊆ need) (ht : targets ⊆ need)
    (hdis : Disjoint base need)
    (hBase : Generates full facts ∅ base)
    (hLower : ∀ r ∈ full, r.2 ∈ need →
      (r.1 \ base, r.2) ∈ reduced ∧ r.1 \ base ⊆ need)
    (hUpper : ∀ r ∈ reduced, ∃ q ∈ full, r = (q.1 \ base, q.2)) :
    Generates full facts seeds targets ↔ Generates reduced ∅ seeds targets :=
  ⟨backward_slice_lower_transfer hf hs ht hdis hLower,
    backward_slice_upper_transfer hBase hUpper⟩

#print axioms backward_slice_lower_transfer
#print axioms backward_slice_upper_transfer
#print axioms backward_slice_generation_iff
end ATK.Oraculo.HornMinimality
