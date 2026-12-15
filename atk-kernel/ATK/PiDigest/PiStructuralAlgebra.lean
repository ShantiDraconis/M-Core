import Mathlib

/-!
# Pi digest audit 107 — `PiStructuralAlgebra` (ported)

Source: `ShantiDraconis/pi-border-primes`, branch `pi-digest-audit-107`, commit `ac33581518e9e96658ba64251a690d5e01e036c1`,
path `formal/PiStructuralAlgebra.lean`, blob `48d65fb40b16049e94227bde497e40291488ef48`.

Namespace moved to `ATK.PiDigest.PiStructuralAlgebra`. Edits:
* none (namespace only)

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. The statements are
about finite digit words, `ZMod 10` or real sums; none of them implies a Millennium statement.
-/


namespace ATK.PiDigest.PiStructuralAlgebra

abbrev Digit := Fin 10
abbrev Word := List Digit

def encode (w : Word) : Nat :=
  w.foldl (fun a d => 10 * a + d.val) 0

def mass (w : Word) : Nat := w.length

def moment (w : Word) : Nat := (w.map Fin.val).sum

def occurrences (d : Digit) (w : Word) : Nat := w.count d

def symmetric (w : Word) : Prop := w.reverse = w

def gap (a b : Nat) : Nat := b - a

theorem mass_append (a b : Word) :
    mass (a ++ b) = mass a + mass b := by
  simp [mass]

theorem moment_append (a b : Word) :
    moment (a ++ b) = moment a + moment b := by
  simp [moment]

theorem occurrences_append (d : Digit) (a b : Word) :
    occurrences d (a ++ b) = occurrences d a + occurrences d b := by
  simp [occurrences]

theorem reversal_involution (w : Word) : w.reverse.reverse = w := by
  simp

theorem reversal_mass (w : Word) : mass w.reverse = mass w := by
  simp [mass]

theorem mirrored_word_symmetric (w : Word) :
    symmetric (w ++ w.reverse) := by
  simp [symmetric, List.reverse_append]

theorem gap_composition (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    gap a c = gap a b + gap b c := by
  unfold gap
  omega

theorem gap_positive (a b : Nat) (h : a < b) : 0 < gap a b := by
  unfold gap
  omega

structure Witness where
  position : Nat
  pattern : Word
  before : Word
  after : Word

def Witness.finish (w : Witness) : Nat := w.position + w.pattern.length

theorem witness_finish_ge (w : Witness) : w.position ≤ w.finish := by
  unfold Witness.finish
  omega

theorem witness_finish_gt (w : Witness) (h : w.pattern.length > 0) :
    w.position < w.finish := by
  unfold Witness.finish
  omega

#print axioms mass_append
#print axioms moment_append
#print axioms occurrences_append
#print axioms reversal_involution
#print axioms reversal_mass
#print axioms mirrored_word_symmetric
#print axioms gap_composition
#print axioms gap_positive
#print axioms witness_finish_ge
#print axioms witness_finish_gt

end ATK.PiDigest.PiStructuralAlgebra
