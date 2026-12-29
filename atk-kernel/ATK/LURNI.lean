import Mathlib

namespace ATK.LURNI

structure ExactTail where
  principal : ℝ
  tail : ℝ

def ExactTail.value (p : ExactTail) : ℝ := p.principal + p.tail

def decompose (x t : ℝ) : ExactTail := ⟨t, x-t⟩

theorem decompose_exact (x t : ℝ) : (decompose x t).value = x := by
  unfold decompose ExactTail.value
  ring

theorem inverse_tail (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    x⁻¹ - t⁻¹ = -(x-t)/(x*t) := by
  field_simp [hx, ht] <;> ring

theorem energy_cross (x y : ℝ) :
    (x+y)^2 = x^2+y^2+2*x*y := by ring

theorem model_energy (s n : ℝ) (hs : s^2 = 2) (hn : n ≠ 0) :
    (-s/(2*n))^2 + (7*s/(2*n))^2 + (2/n)^2 = 29/n^2 := by
  field_simp [hn] <;> nlinarith [hs]

theorem independent_compensation (x y z a b c : ℝ) :
    (x+a)^2+(y+b)^2+(z+c)^2 = 0 ↔
      a = -x ∧ b = -y ∧ c = -z := by
  constructor
  · intro h
    have hx : (x+a)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    have hy : (y+b)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    have hz : (z+c)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring

#print axioms decompose_exact
#print axioms inverse_tail
#print axioms energy_cross
#print axioms model_energy
#print axioms independent_compensation
end ATK.LURNI
