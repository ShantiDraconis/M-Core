import MCore.Real.CanonicalFinalProof
import MCore.Real.MachineRunLemmas

namespace MCore.Real.P01ExactSubset
open CanonicalFinalProof

/-- The one-branch embedding preserves the original finite states, tape,
    transition and clock, with acceptance only at a deterministic halt. -/
def embed {S A : Type} (m : TM S A) (a : S → Bool) : NTM S A where
  initial := m.initial
  blank := m.blank
  transition := fun q sym => [m.transition q sym]
  accepting := fun q => m.halting q && a q
  rejecting := fun q => m.halting q && !a q

theorem embed_run {S A : Type} (m : TM S A) (a : S → Bool)
    (fuel : Nat) (c : Configuration S A) :
    (embed m a).runBranches fuel [c] = [m.run fuel c] := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    cases hh : m.halting c.state <;> cases ha : a c.state <;>
      simp [NTM.runBranches, embed, hh, ha, NTM.successors,
        NTM.stepBranch, TM.run, TM.step, ih]
    all_goals first | exact ih (m.step c) | exact (ih c).trans (congrArg (fun x => [x]) (MachineRunLemmas.run_halted m c hh n))

theorem embed_accepts {S A : Type} (m : TM S A) (a : S → Bool)
    (fuel : Nat) (c : Configuration S A)
    (h : m.HaltsWithin fuel c) :
    (embed m a).AcceptsWithin fuel c ↔ a (m.run fuel c).state = true := by
  unfold NTM.AcceptsWithin
  rw [embed_run]
  unfold TM.HaltsWithin at h
  simp [embed, h]

theorem embed_halts {S A : Type} (m : TM S A) (a : S → Bool)
    (fuel : Nat) (c : Configuration S A)
    (h : m.HaltsWithin fuel c) :
    (embed m a).HaltsWithin fuel c := by
  unfold NTM.HaltsWithin
  rw [embed_run]
  unfold TM.HaltsWithin at h
  simp [embed, h]

theorem inP_implies_inNP (L : BitLanguage) : InP L → InNP L := by
  rintro ⟨r⟩
  let d := r.candidate
  let n : PolyNTMCandidate :=
    { stateCount := d.stateCount
      machine := embed d.machine d.accepting
      blank_none := d.blank_none
      timeBound := d.timeBound
      time_poly := d.time_poly }
  refine ⟨{ candidate := n, decides := ?_ }⟩
  intro x
  have hd := r.decides x
  change d.machine.HaltsWithin (d.timeBound x.length) (initialTMConfig d.machine x) ∧
    (d.accepting (d.machine.run (d.timeBound x.length) (initialTMConfig d.machine x)).state = true ↔ L x) at hd
  exact ⟨embed_halts d.machine d.accepting _ _ hd.1,
    (embed_accepts d.machine d.accepting _ _ hd.1).trans hd.2⟩

#print axioms embed_run
#print axioms embed_accepts
#print axioms embed_halts
#print axioms inP_implies_inNP
end MCore.Real.P01ExactSubset
