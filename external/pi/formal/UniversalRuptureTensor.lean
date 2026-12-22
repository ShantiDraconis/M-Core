import Mathlib
namespace TURR
abbrev Digit := ZMod 10
def shift (g : Nat) (x : Nat → Digit) := fun n => x (n+g)
def affine (a b : Digit) (x : Nat → Digit) := fun n => a*x n+b
def diff (x : Nat → Digit) := fun n => x (n+1)-x n
def residual (x y : Nat → Digit) := fun n => y n-x n
theorem shift_comp (g h : Nat) (x : Nat → Digit) :
 shift g (shift h x) = shift (g+h) x := by
 funext n
 simp [shift, Nat.add_assoc]
theorem affine_comp (a b c d : Digit) (x : Nat → Digit) :
 affine a b (affine c d x) = affine (a*c) (a*d+b) x := by
 funext n
 simp only [affine]
 ring
theorem diff_affine (a b : Digit) (x : Nat → Digit) :
 diff (affine a b x) = fun n => a * diff x n := by
 funext n
 simp only [diff, affine]
 ring
theorem residual_comp (x y z : Nat → Digit) (n : Nat) :
 residual x z n = residual x y n + residual y z n := by
 simp only [residual]
 ring
theorem residual_zero (x y : Nat → Digit) (n : Nat) :
 residual x y n = 0 ↔ y n = x n := by
 exact sub_eq_zero
theorem insertion_length (p q r : List Digit) :
 (p ++ q ++ r).length = p.length + q.length + r.length := by
 simp [Nat.add_assoc]
#print axioms shift_comp
#print axioms affine_comp
#print axioms diff_affine
#print axioms residual_comp
#print axioms residual_zero
#print axioms insertion_length
end TURR
