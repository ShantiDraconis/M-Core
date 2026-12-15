import Mathlib

/-!
# REC06: modular reconvergence formula (new in M-Core)

For the residual dynamics `r ↦ r + c (mod 10)` the residual reaches 0 iff `gcd(c,10) ∣ r`.

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.ModularReconvergence

theorem modular_reconvergence :
    ∀ r < 10, ∀ c < 10, (∃ n < 10, (r + n * c) % 10 = 0) ↔ Nat.gcd c 10 ∣ r := by
  decide

/-- Transcript example: residual 4, increment 1, reconvergence at step 6. -/
theorem example_r4_c1 : (4 + 6 * 1) % 10 = 0 ∧ ∀ n < 6, (4 + n * 1) % 10 ≠ 0 := by
  decide

#print axioms modular_reconvergence
#print axioms example_r4_c1

end ATK.PiDigest.ModularReconvergence
