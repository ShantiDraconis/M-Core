import IndusAlgebraOfRecords
import Lean

namespace RecordRepair50

theorem same_record (e : EntityType) (o : ObjectType) (q : Quantity)
    (s : StateMarker) (a : SealAuthority) (n m : Nat) :
    (parseWithEntonation e o q s a n).record = (parseWithEntonation e o q s a m).record :=
  entonation_preserves_content e o q s a n m

theorem mode_iff_one (e : EntityType) (o : ObjectType) (q : Quantity)
    (s : StateMarker) (a : SealAuthority) (n : Nat) :
    (parseWithEntonation e o q s a n).mode = .possible ↔ n = 1 := by
  simp [parseWithEntonation, parseInscription]

theorem mode_does_not_change_validity (e : EntityType) (o : ObjectType) (q : Quantity)
    (s : StateMarker) (a : SealAuthority) (n m : Nat) :
    validTransaction (parseWithEntonation e o q s a n) ↔
      validTransaction (parseWithEntonation e o q s a m) := by
  simp [validTransaction, parseWithEntonation, parseInscription]

-- Actual consistency condition, not merely existence of an appended ledger.
def Consistent (l : Ledger) : Prop := ∀ t ∈ l.entries, validTransaction t

theorem consistent_update_iff (l : Ledger) (t : Transaction) :
    Consistent (updateLedger l t) ↔ Consistent l ∧ validTransaction t := by
  simp only [Consistent, updateLedger]
  constructor
  · intro h
    exact ⟨fun t ht => h t (List.mem_append_left _ ht), h t (List.mem_append_right _ (by simp))⟩
  · rintro ⟨hl, ht⟩ s hs
    rcases List.mem_append.mp hs with h | h
    · exact hl s h
    · have he : s = t := List.mem_singleton.mp h
      simpa [he] using ht

theorem empty_consistent : Consistent emptyLedger := by
  simp [Consistent, emptyLedger]

theorem actual_update_consistency (l : Ledger) (t : Transaction) (hl : Consistent l)
    (ht : validTransaction t) : Consistent (updateLedger l t) :=
  (consistent_update_iff l t).mpr ⟨hl,ht⟩

theorem invalid_update_counterexample :
    ∃ t : Transaction, (∃ l' : Ledger, l' = updateLedger emptyLedger t) ∧
       ¬ Consistent (updateLedger emptyLedger t) := by
  let t := parse103511 .person .jar 0
  refine ⟨t,⟨updateLedger emptyLedger t,rfl⟩,?_⟩
  intro h
  have ht := ((consistent_update_iff emptyLedger t).mp h).2
  simp [t, validTransaction, parse103511, parseInscription] at ht

theorem replay_ledger (e : EntityType) (o : ObjectType) (q : Quantity)
    (s : StateMarker) (a : SealAuthority) (m : ModalOperator) :
    (executeCommand emptyLedger e o q s a m).entries.length = emptyLedger.entries.length + 1 :=
  ledger_grows e o q s a m

end RecordRepair50
#print axioms entonation_preserves_content
#print axioms ledger_grows
#print axioms RecordRepair50.same_record
#print axioms RecordRepair50.mode_iff_one
#print axioms RecordRepair50.mode_does_not_change_validity
#print axioms RecordRepair50.consistent_update_iff
#print axioms RecordRepair50.empty_consistent
#print axioms RecordRepair50.actual_update_consistency
#print axioms RecordRepair50.invalid_update_counterexample
#print axioms RecordRepair50.replay_ledger
