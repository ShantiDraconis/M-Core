import Mathlib
namespace ATK.CrossDomainCoercivity

theorem coercive_zero (c x y : ℝ) (hc : 0 < c)
    (h : c * x^2 ≤ y) (hy : y = 0) : x = 0 := by
  by_contra hn
  have hp : 0 < x^2 := sq_pos_of_ne_zero hn
  have hh := mul_pos hc hp
  linarith

theorem transfer_bound (a b x y z : ℝ) (ha : 0 ≤ a)
    (h1 : a * y ≤ z) (h2 : b * x ≤ y) :
    (a*b)*x ≤ z := by
  calc
    (a*b)*x = a*(b*x) := by ring
    _ ≤ a*y := mul_le_mul_of_nonneg_left h2 ha
    _ ≤ z := h1

theorem positive_not_uniform :
    (∀ n : ℕ, 0 < (1 : ℝ) / (n+1)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ (1 : ℝ)/(n+1)) := by
  constructor
  · intro n
    positivity
  · rintro ⟨c,hc,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
    have hd : 0 < (n : ℝ)+1 := by positivity
    have hh := (le_div_iff₀ hd).mp (h n)
    have ht := (div_lt_iff₀ hc).mp hn
    nlinarith

#print axioms coercive_zero
#print axioms transfer_bound
#print axioms positive_not_uniform
end ATK.CrossDomainCoercivity
