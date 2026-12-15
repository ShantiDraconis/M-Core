import Mathlib
namespace PiFibonacciTransport
theorem residual_reconstruct (a b c : ZMod 10) : a+b+(c-b-a)=c := by ring
theorem two_step (r s : ZMod 10) : (r+s=0 ∧ r=0) ↔ (r=0 ∧ s=0) := by
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨hr, by simpa [hr] using h⟩
  · rintro ⟨hr, hs⟩
    simp [hr, hs]
theorem centered_cycle : (4:ℤ)-2-2=0 := by norm_num
theorem centered_prefix (n : ℕ) : (if n%3=0 then (0:ℤ) else if n%3=1 then 4 else 2) ≤ 4 := by split_ifs <;> norm_num
theorem transport (a b r : ℝ) (h : a=b+r) (hb : |b| ≤ 4/3) : |a| ≤ 4/3+|r| := by
  rw [h]
  exact (abs_add _ _).trans (add_le_add_right hb _)
end PiFibonacciTransport
