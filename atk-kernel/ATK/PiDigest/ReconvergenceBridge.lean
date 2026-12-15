import Mathlib

/-!
# Pi digest audit 107 — `ReconvergenceBridge` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `fbaef76a1743809f205e06afe4e2453d27c7e1c0`,
path `formal/ReconvergenceBridge.lean`, blob `ce62332220ba598b61e2b8c4feb26e9d8193acdc`.

Namespace moved to `ATK.PiDigest.ReconvergenceBridge`. Edits:
* none (namespace only)

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.ReconvergenceBridge
theorem residual_telescoping (f : Nat → ℝ) (n : Nat) :
 (∑ i ∈ Finset.range n, (f (i+1)-f i)) = f n-f 0 := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ, ih]
   ring
theorem block_bound (r b : Nat → ℝ) (n : Nat)
 (h : ∀ i ∈ Finset.range n, |r i| ≤ b i) :
 |∑ i ∈ Finset.range n, r i| ≤ ∑ i ∈ Finset.range n, b i := by
 calc
  _ ≤ ∑ i ∈ Finset.range n, |r i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ _ := Finset.sum_le_sum h
theorem descent_bound (E : Nat → Nat)
 (h : ∀ n, E n > 0 → E (n+1) < E n) :
 ∃ n ≤ E 0, E n = 0 := by
 by_contra hn
 push_neg at hn
 have hb : ∀ n ≤ E 0, E n + n ≤ E 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
   intro hle
   have hp := hn n (by omega)
   have hd := h n (by omega)
   have hi := ih (by omega)
   omega
 have hz := hb (E 0) (le_refl _)
 have hp := hn (E 0) (le_refl _)
 omega
#print axioms residual_telescoping
#print axioms block_bound
#print axioms descent_bound
end ATK.PiDigest.ReconvergenceBridge
