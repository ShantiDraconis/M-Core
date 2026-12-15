import Mathlib
namespace TailExactWitnesses
theorem quartet_energy (d : ℝ) : d^2+d^2+(-d)^2+(-d)^2=4*d^2 := by ring
theorem quartet_zero_iff (d : ℝ) : d^2+d^2+(-d)^2+(-d)^2=0 ↔ d=0 := by
  constructor
  · intro h
    nlinarith
  · intro h
    simp [h]
theorem quartet_sum (d : ℝ) : d+d+(-d)+(-d)=0 := by ring
theorem trivial_spacing (n : ℤ) : -2*(n+1)-(-2*n) = -2 := by ring
theorem trivial_curvature (n : ℤ) : -2*(n+2)-2*(-2*(n+1))+(-2*n)=0 := by ring
theorem imaginary_cycle : (1 : ℂ)+Complex.I-1-Complex.I=0 := by ring
theorem imaginary_period (n : ℕ) : Complex.I^(n+4)=Complex.I^n := by
  rw [pow_add]
  have h : Complex.I^4 = 1 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [h, mul_one]
theorem pair_energy_zero (a b : ℝ) : a^2+b^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · rintro ⟨rfl,rfl⟩
    norm_num
theorem centered_cycle : (4 : ℤ)-2-2=0 := by norm_num
theorem prime_division_reconstruct (p q r : ℕ) : (p*q+r)-r=p*q := by omega
end TailExactWitnesses
