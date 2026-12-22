namespace Harappan
structure PositionCounts where
  isolated : Nat
  initial : Nat
  medial : Nat
  final : Nat
  deriving DecidableEq, Repr

def PositionCounts.total (p : PositionCounts) : Nat :=
  p.isolated + p.initial + p.medial + p.final

def PositionCounts.merge (a b : PositionCounts) : PositionCounts :=
  ⟨a.isolated+b.isolated, a.initial+b.initial, a.medial+b.medial, a.final+b.final⟩

theorem merge_total (a b : PositionCounts) :
    (a.merge b).total = a.total + b.total := by
  simp [PositionCounts.merge, PositionCounts.total]
  omega

def transcribed : PositionCounts := ⟨190,3009,7197,2976⟩
def printed : PositionCounts := ⟨190,3010,7196,2976⟩
theorem transcribed_total : transcribed.total = 13372 := by decide
theorem printed_total : printed.total = 13372 := by decide
theorem equal_totals : transcribed.total = printed.total := by decide
theorem different_profiles : transcribed ≠ printed := by decide
end Harappan
