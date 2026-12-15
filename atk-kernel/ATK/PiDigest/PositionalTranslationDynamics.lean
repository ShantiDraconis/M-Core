import Mathlib

/-!
# Pi digest audit 107 — `PositionalTranslationDynamics` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `b1ca43e73fa57f9a55e7f35fba7520bac0466c51`,
path `formal/PositionalTranslationDynamics.lean`, blob `9a881c52d97d6a06b552e482cd4aa7ffcf226179`.

Namespace moved to `ATK.PiDigest.PositionalTranslationDynamics`. Edits:
* simp may close the goal before `ring` (error: no goals); definitional `show` instead
* explicit index rewrite instead of congr depth

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/

namespace ATK.PiDigest.PositionalTranslationDynamics
abbrev Digit := ZMod 10
def shift (x : Nat → Digit) (L : Nat) : Nat → Digit := fun n => x (n+L)
def translate (x : Nat → Digit) (c : Digit) : Nat → Digit := fun n => x n+c
def diff (x : Nat → Digit) : Nat → Digit := fun n => x (n+1)-x n
def residual (x : Nat → Digit) (L : Nat) (c : Digit) (n : Nat) : Digit :=
  x (n+L)-x n-c
theorem diff_translate (x : Nat → Digit) (c : Digit) :
    diff (translate x c) = diff x := by
  funext n
  show x (n+1) + c - (x n + c) = x (n+1) - x n
  ring
theorem diff_shift (x : Nat → Digit) (L : Nat) :
    diff (shift x L) = shift (diff x) L := by
  funext n
  show x (n + 1 + L) - x (n + L) = x (n + L + 1) - x (n + L)
  rw [Nat.add_right_comm n 1 L]
theorem translate_comp (x : Nat → Digit) (a b : Digit) :
    translate (translate x a) b = translate x (a+b) := by
  funext n
  simp [translate, add_assoc]
theorem residual_zero_iff (x : Nat → Digit) (L : Nat) (c : Digit) (n : Nat) :
    residual x L c n = 0 ↔ x (n+L) = x n+c := by
  unfold residual
  constructor <;> intro h
  · linear_combination h
  · rw [h]
    ring
theorem witness_first : (2 : Digit)-0 = 3-1 := by decide
theorem witness_second : (7 : Digit)-2 = 8-3 := by decide
theorem witness_curvature : (7 : Digit)-2*2+0 = 8-2*3+1 := by decide
#print axioms diff_translate
#print axioms diff_shift
#print axioms translate_comp
#print axioms residual_zero_iff
#print axioms witness_first
#print axioms witness_second
#print axioms witness_curvature
end ATK.PiDigest.PositionalTranslationDynamics
