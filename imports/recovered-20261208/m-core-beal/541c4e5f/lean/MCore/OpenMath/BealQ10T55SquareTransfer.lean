import Mathlib

namespace MCore.OpenMath.BealQ10

theorem quartic_to_square_signature (a b c p q : Nat)
    (h : a ^ 4 + b ^ p = c ^ q) :
    (a ^ 2) ^ 2 + b ^ p = c ^ q := by
  calc
    (a ^ 2) ^ 2 + b ^ p = a ^ 4 + b ^ p := by ring
    _ = c ^ q := h

def SquareConstrainedExclusion (p q : Nat) : Prop :=
  ∀ u b c : Nat, 0 < u → 0 < b → 0 < c →
    Nat.Coprime u b →
    (∃ a : Nat, u = a ^ 2) →
    u ^ 2 + b ^ p = c ^ q → False

theorem t55_square_transfer (p q : Nat)
    (H : SquareConstrainedExclusion p q)
    (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b)
    (he : a ^ 4 + b ^ p = c ^ q) : False := by
  exact H (a ^ 2) b c (by positivity) hb hc
    (hab.pow_left 2) ⟨a, rfl⟩
    (quartic_to_square_signature a b c p q he)

#print axioms MCore.OpenMath.BealQ10.quartic_to_square_signature
#print axioms MCore.OpenMath.BealQ10.t55_square_transfer
end MCore.OpenMath.BealQ10
