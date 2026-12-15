import Mathlib
namespace PositionalTranslationDynamics
abbrev Digit := ZMod 10
def shift (x : Nat → Digit) (L : Nat) : Nat → Digit := fun n => x (n+L)
def translate (x : Nat → Digit) (c : Digit) : Nat → Digit := fun n => x n+c
def diff (x : Nat → Digit) : Nat → Digit := fun n => x (n+1)-x n
def residual (x : Nat → Digit) (L : Nat) (c : Digit) (n : Nat) : Digit :=
  x (n+L)-x n-c
theorem diff_translate (x : Nat → Digit) (c : Digit) :
    diff (translate x c) = diff x := by
  funext n
  simp [diff, translate]
  ring
theorem diff_shift (x : Nat → Digit) (L : Nat) :
    diff (shift x L) = shift (diff x) L := by
  funext n
  simp only [diff, shift]
  congr 2 <;> omega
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
end PositionalTranslationDynamics
