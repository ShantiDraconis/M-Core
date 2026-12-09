import Lean
namespace MCore
theorem incompatible_residues (a b c : Nat) (ha : a % 8 = 1) (hb : b % 8 = 1) (hc : c % 8 = 1) : a + b ≠ c := by omega
#print axioms incompatible_residues
-- Candidate below is intentionally not claimed verified until compilation.
end MCore
