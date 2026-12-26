import MCore.Real.CanonicalSATParserInitProof
import MCore.Real.CanonicalSATSlotParserSpec
import MCore.Real.MachineRunLemmas

namespace MCore
namespace Real
namespace CanonicalSATParserHeadProof

open CanonicalFinalProof
open CanonicalCircuitBits
open CanonicalSATParserMachine
open CanonicalSATParserInitProof
open CanonicalSATSlotParserSpec
open CanonicalSATSlotLog

private theorem replicate_add_local {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

private theorem encodeNat_length_local (i : Nat) :
    (encodeNat i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [encodeNat, List.length_cons, ih]

def phaseConfig
    (q : Fin 25)
    (leftBlankCount : Nat)
    (unread : BitString)
    (log : SlotLog) :
    Configuration (Fin 25) (Option Bool) :=
  match unread with
  | [] =>
      { state := q
        tape :=
          { left := List.replicate leftBlankCount none
            head := none
            right := log.map some } }
  | b :: bs =>
      { state := q
        tape :=
          { left := List.replicate leftBlankCount none
            head := some b
            right := bs.map some ++ none :: log.map some } }

@[simp] theorem phaseConfig_state
    (q : Fin 25)
    (leftBlankCount : Nat)
    (unread : BitString)
    (log : SlotLog) :
    (phaseConfig q leftBlankCount unread log).state = q := by
  cases unread <;> rfl

@[simp] theorem phaseConfig_tag :
    phaseConfig 4 = boundaryConfig := by
  funext pad unread log
  cases unread <;> rfl

theorem step_erase_right
    (q q' : Fin 25)
    (pad : Nat)
    (b : Bool)
    (rest : BitString)
    (log : SlotLog)
    (htrans : parserMachine.transition q (some b) = (q', none, .right)) :
    parserMachine.step (phaseConfig q pad (b :: rest) log) =
      phaseConfig q' (pad + 1) rest log := by
  cases rest <;>
    simp only [phaseConfig, TM.step, Tape.write, htrans, Tape.move,
      parserMachine_blank_none, List.map, List.nil_append, List.cons_append,
      List.replicate_succ]

/-- One erasing right step, unfolded through `TM.run`. -/
theorem run_erase_succ
    {q q' : Fin 25} {b : Bool}
    (n pad : Nat)
    (rest : BitString)
    (log : SlotLog)
    (htrans : parserMachine.transition q (some b) = (q', none, .right))
    (hhalt : parserMachine.halting q = false) :
    parserMachine.run (n + 1) (phaseConfig q pad (b :: rest) log) =
      parserMachine.run n (phaseConfig q' (pad + 1) rest log) := by
  rw [TM.run, phaseConfig_state, hhalt]
  simp only [Bool.false_eq_true, ite_false]
  rw [step_erase_right q q' pad b rest log htrans]

@[simp] theorem not_halted_4 :
    parserMachine.halting (4 : Fin 25) = false := by decide
@[simp] theorem not_halted_5 :
    parserMachine.halting (5 : Fin 25) = false := by decide
@[simp] theorem not_halted_6 :
    parserMachine.halting (6 : Fin 25) = false := by decide
@[simp] theorem not_halted_7 :
    parserMachine.halting (7 : Fin 25) = false := by decide
@[simp] theorem not_halted_8 :
    parserMachine.halting (8 : Fin 25) = false := by decide
@[simp] theorem not_halted_9 :
    parserMachine.halting (9 : Fin 25) = false := by decide
@[simp] theorem not_halted_10 :
    parserMachine.halting (10 : Fin 25) = false := by decide

theorem tag_input_run
    (pad : Nat) (payload : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: false :: false :: payload) log) =
      phaseConfig 10 (pad + 3) payload log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem tag_const_false_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: false :: true :: tail) log) =
      phaseConfig 11 (pad + 3) tail log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem tag_const_true_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: true :: false :: tail) log) =
      phaseConfig 11 (pad + 3) tail log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem tag_not_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: true :: true :: tail) log) =
      phaseConfig 4 (pad + 3) tail log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem tag_and_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (true :: false :: false :: tail) log) =
      phaseConfig 18 (pad + 3) tail log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem tag_or_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (true :: false :: true :: tail) log) =
      phaseConfig 18 (pad + 3) tail log := by
  rw [run_erase_succ 2 pad _ log rfl (by decide),
    run_erase_succ 1 _ _ log rfl (by decide),
    run_erase_succ 0 _ _ log rfl (by decide)]
  rfl

theorem var_payload_run
    (pad i : Nat)
    (tail : BitString)
    (log : SlotLog) :
    parserMachine.run (i + 1)
      (phaseConfig 10 pad (encodeNat i ++ tail) log) =
      phaseConfig 11 (pad + (i + 1)) tail log := by
  induction i generalizing pad with
  | zero =>
      show parserMachine.run 1 (phaseConfig 10 pad (false :: tail) log) = _
      rw [run_erase_succ 0 pad tail log rfl (by decide)]
      rfl
  | succ i ih =>
      show parserMachine.run (i + 1 + 1)
          (phaseConfig 10 pad (true :: (encodeNat i ++ tail)) log) = _
      rw [run_erase_succ (i + 1) pad _ log rfl (by decide), ih (pad + 1)]
      rw [Nat.add_assoc pad 1 (i + 1), Nat.add_comm 1 (i + 1)]

def continuationState : Head → Fin 25
  | .input _ => 11
  | .const _ => 11
  | .not => 4
  | .and => 18
  | .or => 18

/-- Exact operational consumption of one parsed head. -/
theorem consumeHead_run
    (pad : Nat)
    (h : Head)
    (tail : BitString)
    (log : SlotLog) :
    parserMachine.run h.encode.length
      (phaseConfig 4 pad (h.encode ++ tail) log) =
      phaseConfig (continuationState h)
        (pad + h.encode.length) tail log := by
  cases h with
  | input i =>
      have hlen : (Head.encode (.input i)).length = 3 + (i + 1) := by
        show ([false, false, false] ++ encodeNat i).length = 3 + (i + 1)
        rw [List.length_append, encodeNat_length_local]
        rfl
      rw [hlen, MachineRunLemmas.run_add]
      show parserMachine.run (i + 1)
          (parserMachine.run 3
            (phaseConfig 4 pad (false :: false :: false :: (encodeNat i ++ tail)) log)) = _
      rw [tag_input_run, var_payload_run]
      show phaseConfig 11 (pad + 3 + (i + 1)) tail log =
        phaseConfig 11 (pad + (3 + (i + 1))) tail log
      rw [Nat.add_assoc]
  | const b =>
      cases b
      · exact tag_const_false_run pad tail log
      · exact tag_const_true_run pad tail log
  | not => exact tag_not_run pad tail log
  | and => exact tag_and_run pad tail log
  | or => exact tag_or_run pad tail log

#print axioms MCore.Real.CanonicalSATParserHeadProof.tag_input_run
#print axioms MCore.Real.CanonicalSATParserHeadProof.var_payload_run
#print axioms MCore.Real.CanonicalSATParserHeadProof.consumeHead_run

end CanonicalSATParserHeadProof
end Real
end MCore
