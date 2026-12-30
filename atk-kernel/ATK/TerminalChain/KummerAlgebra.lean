import Mathlib
namespace ATK.TerminalChain
-- Pointwise algebraic core; continuity and Galois action belong to the native model.
theorem lift_torsion {A : Type*} [AddCommGroup A] (n : ℕ) (z b : A)
    (h : n • z = n • b) : n • (z - b) = 0 := by
  rw [nsmul_sub, h, sub_self]
end ATK.TerminalChain
