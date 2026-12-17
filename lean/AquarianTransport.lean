import Mathlib
namespace AquarianTransport
def transport (r : ℝ) : ℝ := 2*r+r^2
theorem factorization (b : ℝ) : b^2-1=(b-1)*(b+1) := by ring
theorem identity (r : ℝ) : (1+r)^2-1=transport r := by unfold transport; ring
theorem bounds (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    2*r ≤ transport r ∧ transport r ≤ 3*r := by
  unfold transport
  constructor
  · nlinarith [sq_nonneg r]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem zero_iff (r : ℝ) (hr : 0 ≤ r) : transport r = 0 ↔ r = 0 := by
  constructor
  · intro h
    unfold transport at h
    nlinarith [sq_nonneg r]
  · rintro rfl
    norm_num [transport]
theorem metric_transport (c dt dx : ℝ) :
    -(c*dt)^2+(dx+c*dt)^2=dx^2+2*c*dx*dt := by ring
theorem joint_zero (a b d : ℝ) : a^2+b^2+d^2=0 ↔ a=0 ∧ b=0 ∧ d=0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num
theorem upper_sharp : transport 1 = 3 := by norm_num [transport]
theorem lower_sharp (k : ℝ) (hk : 2 < k) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ transport r < k*r := by
  let r := min 1 ((k-2)/2)
  have hr : 0 < r := by dsimp [r]; exact lt_min (by norm_num) (by linarith)
  have h1 : r ≤ 1 := min_le_left _ _
  have h2 : r ≤ (k-2)/2 := min_le_right _ _
  refine ⟨r,hr,h1,?_⟩
  unfold transport
  nlinarith [mul_pos hr (show 0 < k-2-r by linarith)]
#print axioms factorization
#print axioms identity
#print axioms bounds
#print axioms zero_iff
#print axioms metric_transport
#print axioms joint_zero
#print axioms upper_sharp
#print axioms lower_sharp
end AquarianTransport
