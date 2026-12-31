import MCore.Real.P02UniversalLowerBound
import MCore.Real.MonotoneClockRepair

namespace MCore.Real.P02UniversalLowerBound.Repair
open CanonicalFinalProof
open CanonicalFinalProof.ClockRepair

/-- Exact corrected consumer: the adversary only needs to address total machines.
A non-total candidate has an input failing the halting clause already. -/
theorem semantic_adversary_closes_without_universal_totality (A : SemanticAdversary) :
    UniversalSATLowerBound := by
  classical
  intro M
  by_cases h : TotalClockedCandidate M
  · exact ⟨A.counterexample M, (failureAt_of_totalClocked_iff_mismatch M h _).mpr (A.mismatch M h)⟩
  · have hn : ¬ ∀ x : BitString, HaltsAtDeclaredBound M x := fun ht => h ⟨ht⟩
    obtain ⟨x,hx⟩ := not_forall.mp hn
    exact ⟨x,(failureAt_iff_nonhalting_or_mismatch M x).mpr (Or.inl hx)⟩

/-- The repaired semantic adversary claim has exactly the original strength. -/
theorem semantic_adversary_iff_lower_bound :
    Nonempty SemanticAdversary ↔ UniversalSATLowerBound := by
  classical
  constructor
  · rintro ⟨A⟩
    exact semantic_adversary_closes_without_universal_totality A
  · intro H
    let f (M : PolyDTMCandidate) := Classical.choose (H M)
    exact ⟨⟨f,fun M h => (failureAt_of_totalClocked_iff_mismatch M h _).mp (Classical.choose_spec (H M))⟩⟩

/-- A candidate total under its own clock stays total under any majorant. -/
theorem total_replaceClock (M : PolyDTMCandidate) (c e : Nat)
    (hbound : ∀ n, M.timeBound n ≤ c * (n+1)^e) (ht : TotalClockedCandidate M) :
    TotalClockedCandidate (replaceClock M c e) := by
  constructor
  intro x
  have h := ht.halts x
  change M.machine.HaltsWithin (M.timeBound x.length) (initialTMConfig M.machine x) at h
  change M.machine.HaltsWithin (c * (x.length+1)^e) (initialTMConfig M.machine x)
  unfold TM.HaltsWithin
  rw [run_stable_of_le M.machine _ _ _ (hbound _) h]
  exact h

theorem accepts_replaceClock (M : PolyDTMCandidate) (c e : Nat)
    (hbound : ∀ n, M.timeBound n ≤ c * (n+1)^e) (ht : TotalClockedCandidate M)
    (x : BitString) :
    AcceptsAtDeclaredBound (replaceClock M c e) x ↔ AcceptsAtDeclaredBound M x := by
  have h := ht.halts x
  change M.machine.HaltsWithin (M.timeBound x.length) (initialTMConfig M.machine x) at h
  change (M.accepting (M.machine.run (c * (x.length+1)^e) (initialTMConfig M.machine x)).state = true) ↔
    (M.accepting (M.machine.run (M.timeBound x.length) (initialTMConfig M.machine x)).state = true)
  rw [run_stable_of_le M.machine _ _ _ (hbound _) h]

/-- It suffices to find a semantic mismatch for total machines equipped with
a literal polynomial clock, preserving all finite control and input semantics. -/
def LiteralClockSemanticAdversary : Prop :=
    ∀ (M : PolyDTMCandidate) (c e : Nat), TotalClockedCandidate (replaceClock M c e) →
      ∃ x : BitString, SemanticMismatch (replaceClock M c e) x

theorem literal_clock_semantic_iff :
    LiteralClockSemanticAdversary ↔ UniversalSATLowerBound := by
  classical
  constructor
  · intro H M
    by_cases ht : TotalClockedCandidate M
    · obtain ⟨c,e,hbound⟩ := M.time_poly
      obtain ⟨x,hx⟩ := H M c e (total_replaceClock M c e hbound ht)
      refine ⟨x,(failureAt_of_totalClocked_iff_mismatch M ht x).mpr ?_⟩
      unfold SemanticMismatch at *
      rw [accepts_replaceClock M c e hbound ht x] at hx
      exact hx
    · have hn : ¬ ∀ x : BitString, HaltsAtDeclaredBound M x := fun h => ht ⟨h⟩
      obtain ⟨x,hx⟩ := not_forall.mp hn
      exact ⟨x,(failureAt_iff_nonhalting_or_mismatch M x).mpr (Or.inl hx)⟩
  · intro H M c e ht
    obtain ⟨x,hx⟩ := H (replaceClock M c e)
    exact ⟨x,(failureAt_of_totalClocked_iff_mismatch _ ht _).mp hx⟩

theorem literal_clock_closes_notInP (h : LiteralClockSemanticAdversary) :
    ¬ InP SATTarget :=
  universalSATLowerBound_iff_notInP.mp (literal_clock_semantic_iff.mp h)

#print axioms semantic_adversary_closes_without_universal_totality
#print axioms semantic_adversary_iff_lower_bound
#print axioms total_replaceClock
#print axioms accepts_replaceClock
#print axioms literal_clock_semantic_iff
#print axioms literal_clock_closes_notInP
end MCore.Real.P02UniversalLowerBound.Repair
