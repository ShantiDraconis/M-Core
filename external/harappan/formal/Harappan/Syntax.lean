import Harappan.ISA
namespace Harappan
def boundaryCounts (xs : List Opcode) : Nat × Nat :=
  if xs.isEmpty then (0,0) else (1,1)
theorem empty_boundary : boundaryCounts [] = (0,0) := rfl
theorem nonempty_boundary (a : Opcode) (xs : List Opcode) :
    boundaryCounts (a::xs) = (1,1) := rfl
def terminalCandidate (xs : List Opcode) : Prop := xs.getLast? = some Opcode.term_eof
theorem singleton_terminal : terminalCandidate [Opcode.term_eof] := rfl
end Harappan
