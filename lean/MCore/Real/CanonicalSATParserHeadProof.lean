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
  | succ m ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
      rfl

private theorem encodeNat_length_local (i : Nat) :
    (encodeNat i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [encodeNat, ih, Nat.add_assoc]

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
    simp only [phaseConfig, TM.step, htrans, Tape.write, Tape.move, List.map_nil, List.map_cons, List.nil_append, List.cons_append, List.replicate_succ]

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
  cases payload <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem tag_const_false_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: false :: true :: tail) log) =
      phaseConfig 11 (pad + 3) tail log := by
  cases tail <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem tag_const_true_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: true :: false :: tail) log) =
      phaseConfig 11 (pad + 3) tail log := by
  cases tail <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem tag_not_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (false :: true :: true :: tail) log) =
      phaseConfig 4 (pad + 3) tail log := by
  cases tail <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem tag_and_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (true :: false :: false :: tail) log) =
      phaseConfig 18 (pad + 3) tail log := by
  cases tail <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem tag_or_run
    (pad : Nat) (tail : BitString) (log : SlotLog) :
    parserMachine.run 3
      (phaseConfig 4 pad
        (true :: false :: true :: tail) log) =
      phaseConfig 18 (pad + 3) tail log := by
  cases tail <;>
    simp [TM.run, parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
      List.replicate_succ, Nat.add_assoc]

theorem var_payload_run
    (pad i : Nat)
    (tail : BitString)
    (log : SlotLog) :
    parserMachine.run (i + 1)
      (phaseConfig 10 pad (encodeNat i ++ tail) log) =
      phaseConfig 11 (pad + (i + 1)) tail log := by
  induction i generalizing pad with
  | zero =>
      cases tail <;>
        simp [encodeNat, TM.run, parserMachine, phaseConfig, TM.step,
          Tape.write, Tape.move, List.replicate_succ, Nat.add_assoc]
  | succ i ih =>
      rw [show Nat.succ i + 1 = (i + 1) + 1 by omega]
      simp only [encodeNat, List.cons_append]
      rw [TM.run]
      rw [phaseConfig_state, not_halted_10]
      have hstep :
          parserMachine.step
            (phaseConfig 10 pad (true :: (encodeNat i ++ tail)) log) =
          phaseConfig 10 (pad + 1) (encodeNat i ++ tail) log := by
        cases (encodeNat i ++ tail) <;>
          simp [parserMachine, phaseConfig, TM.step, Tape.write, Tape.move,
            List.replicate_succ, Nat.add_assoc]
      rw [hstep]
      rw [ih (pad + 1)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show pad + 1 + (i + 1) = pad + (i + 1 + 1) by omega]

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
      rw [show Head.encode (.input i) =
          false :: false :: false :: encodeNat i by rfl]
      rw [show (false :: false :: false :: encodeNat i).length =
          3 + (i + 1) by
            simp [encodeNat_length_local] <;> omega]
      rw [MachineRunLemmas.run_add]
      simp only [List.cons_append]
      rw [tag_input_run]
      rw [var_payload_run]
      simp only [continuationState]
      rw [show pad + 3 + (i + 1) = pad + (3 + (i + 1)) by omega]
  | const b =>
      cases b <;>
        first | exact tag_const_false_run pad tail log | exact tag_const_true_run pad tail log
  | not =>
      exact tag_not_run pad tail log
  | and =>
      exact tag_and_run pad tail log
  | or =>
      exact tag_or_run pad tail log

#print axioms MCore.Real.CanonicalSATParserHeadProof.tag_input_run
#print axioms MCore.Real.CanonicalSATParserHeadProof.var_payload_run
#print axioms MCore.Real.CanonicalSATParserHeadProof.consumeHead_run

end CanonicalSATParserHeadProof
end Real
end MCore
