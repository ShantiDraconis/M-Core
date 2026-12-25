import MCore.Real.CanonicalSATFrameAttack
import MCore.Real.CanonicalSATFrameMachineV2

namespace MCore.Real.P01ExactFrameObstruction
open CanonicalFinalProof CanonicalSATFrameAttack

def extent {Symbol : Type} (t : Tape Symbol) : Nat :=
  t.left.length + t.right.length

theorem move_extent {Symbol : Type} (blank : Symbol) (d : Direction) (t : Tape Symbol) :
    extent t ≤ extent (Tape.move blank d t) := by
  cases t with
  | mk l h r =>
    cases d <;> cases l <;> cases r <;>
      simp [extent, Tape.move] <;> omega

theorem step_extent {State Symbol : Type} (m : TM State Symbol)
    (c : Configuration State Symbol) :
    extent c.tape ≤ extent (m.step c).tape := by
  unfold TM.step
  split
  rename_i q s d h
  exact move_extent m.blank d (c.tape.write s)

theorem run_extent {State Symbol : Type} (m : TM State Symbol)
    (k : Nat) (c : Configuration State Symbol) :
    extent c.tape ≤ extent (m.run k c).tape := by
  induction k generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [TM.run]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (step_extent m c) (ih (m.step c))

/-- The historical raw-list equality asks a TM to shrink its allocated tape,
    which the fixed operational model cannot do even on one frame. -/
theorem exact_frame_tape_impossible : ¬ FrameTapeOperationalGap := by
  rintro ⟨C⟩
  have he := run_extent C.machine
    (C.timeBound (popCommand [Frame.neg]).length)
    (initialTMConfig C.machine (popCommand [Frame.neg]))
  rw [C.pop_correct Frame.neg []] at he
  change 3 ≤ 0 at he
  omega

#print axioms move_extent
#print axioms step_extent
#print axioms run_extent
#print axioms exact_frame_tape_impossible
end MCore.Real.P01ExactFrameObstruction
