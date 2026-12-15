import Mathlib

/-!
# Pi digest audit 107 — `TailProducers` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `759a3af49592b345d306352d0a385b7d90c7e926`,
path `formal/TailProducers.lean`, blob `1213426284e53a46885f9232434390dfd2c84cda`.

Namespace moved to `ATK.PiDigest.TailProducers`. Edits:
* Nat.ModEq term proof; the original simp with Nat.add_mod can loop
* term-mode proof
* div_lt_div_right is not in pinned Mathlib 56a00585; div_lt_div_of_pos_right is
* statement flagged as vacuous

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.TailProducers
def append (p d : ℕ) := 10*p+d
def join (p b k : ℕ) := 10^k*p+b
theorem join_comp (p b c k l : ℕ) :
 join (join p b k) c l = join p (join b c l) (k+l) := by
 simp only [join,pow_add]
 ring
theorem append_mod (p d m : ℕ) :
 append p d % m = (10*(p%m)+d%m)%m :=
 ((Nat.mod_modEq p m).symm.mul_left 10).add (Nat.mod_modEq d m).symm
theorem tail_reconstruct (p c scale : ℝ) (h : scale ≠ 0) :
 (p+c)/scale = p/scale+c/scale := add_div _ _ _
theorem tail_bound (c scale : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hs : 0 < scale) :
 0 ≤ c/scale ∧ c/scale < 1/scale :=
 ⟨div_nonneg hc hs.le, div_lt_div_of_pos_right hc1 hs⟩
theorem finite_witness : join 987654 89709 5 = 98765489709 := by decide
/-- VACUOUS as stated: `0 = 0` in `ZMod 3` and `ZMod 19`. It does not encode the reported
divisibility of the 98 369 536-digit segment by 3 and 19; kept for provenance, not a witness. -/
theorem segment_divisibility : (0 : ZMod 3) = 0 ∧ (0 : ZMod 19) = 0 := by decide
#print axioms join_comp
#print axioms append_mod
#print axioms tail_reconstruct
#print axioms tail_bound
#print axioms finite_witness
end ATK.PiDigest.TailProducers
