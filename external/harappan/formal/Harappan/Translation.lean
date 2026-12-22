import Harappan.Semantics
namespace Harappan
def proposedReading (id : Nat) : Option String :=
  (proposedReadings.find? (fun r => r.1 == id)).map Prod.snd
def interpretTokens (ids : List Nat) : List (Option String) :=
  ids.map proposedReading
theorem interpretation_length (ids : List Nat) :
    (interpretTokens ids).length = ids.length := by simp [interpretTokens]
theorem interpretation_append (a b : List Nat) :
    interpretTokens (a ++ b) = interpretTokens a ++ interpretTokens b := by
  simp [interpretTokens]
end Harappan
