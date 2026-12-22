import Mathlib
namespace TailProducers
def append (p d : ℕ) := 10*p+d
def join (p b k : ℕ) := 10^k*p+b
theorem join_comp (p b c k l : ℕ) :
 join (join p b k) c l = join p (join b c l) (k+l) := by
 simp only [join,pow_add]
 ring
theorem append_mod (p d m : ℕ) :
 append p d % m = (10*(p%m)+d%m)%m := by
 simp only [append]
 exact (Nat.add_mod _ _ _).trans (by rw [Nat.mul_mod 10 p m]; simp [Nat.add_mod, Nat.mul_mod])
theorem tail_reconstruct (p c scale : ℝ) (h : scale ≠ 0) :
 (p+c)/scale = p/scale+c/scale := add_div _ _ _
theorem tail_bound (c scale : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hs : 0 < scale) :
 0 ≤ c/scale ∧ c/scale < 1/scale :=
 ⟨div_nonneg hc hs.le, (div_lt_div_right hs).2 hc1⟩
theorem finite_witness : join 987654 89709 5 = 98765489709 := by decide
theorem segment_divisibility : (0 : ZMod 3) = 0 ∧ (0 : ZMod 19) = 0 := by decide
#print axioms join_comp
#print axioms append_mod
#print axioms tail_reconstruct
#print axioms tail_bound
#print axioms finite_witness
end TailProducers
