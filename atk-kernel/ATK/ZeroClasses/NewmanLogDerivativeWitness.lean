import Mathlib
namespace ATK.ZeroClasses.NewmanLogDerivativeWitness

theorem positive_denominator (x y r : ℝ) (hy : y ≠ 0) :
    0 < (x-r)^2+y^2 := by
  have h : 0 < y^2 := sq_pos_of_ne_zero hy
  nlinarith [sq_nonneg (x-r)]

theorem positive_weight (x y r m : ℝ) (hy : y ≠ 0) (hm : 0 < m) :
    0 < m / ((x-r)^2+y^2) :=
  div_pos hm (positive_denominator x y r hy)

theorem nonreal_log_derivative (y W : ℝ) (hy : y ≠ 0) (hW : 0 < W) :
    -y * W ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hy) (ne_of_gt hW)

theorem no_nonreal_cancellation (a y W : ℝ) (ha : a ≠ 0)
    (hy : y ≠ 0) (hW : 0 < W) :
    a * (-y * W) ≠ 0 :=
  mul_ne_zero ha (nonreal_log_derivative y W hy hW)

def RealZeros (F : ℂ → ℂ) : Prop := ∀ z, F z = 0 → z.im = 0

theorem preserve_real_zeros_of_log_sign (F G : ℂ → ℂ) (a : ℝ)
    (hF : RealZeros F)
    (hlog : ∀ z : ℂ, z.im ≠ 0 →
      ∃ W : ℝ, 0 < W ∧ (G z / F z).im = -z.im * W) :
    RealZeros (fun z => F z + (a : ℂ) * G z) := by
  intro z hz
  by_contra hy
  have hf : F z ≠ 0 := fun h => hy (hF z h)
  obtain ⟨W,hW,hw⟩ := hlog z hy
  have hq : (1 : ℂ) + (a : ℂ) * (G z / F z) = 0 := by
    apply (mul_right_cancel₀ hf)
    rw [zero_mul]
    calc
      ((1 : ℂ) + (a : ℂ) * (G z / F z)) * F z =
        F z + (a : ℂ) * G z := by
          field_simp
      _ = 0 := hz
  have hi := congrArg Complex.im hq
  simp [Complex.add_im, Complex.mul_im, hw] at hi
  by_cases ha : a = 0
  · subst a
    simp at hz
    exact hf hz
  · exact no_nonreal_cancellation a z.im W ha hy hW (by
      calc
        a * (-z.im * W) = (1 + (a : ℂ) * (G z / F z)).im := by
          simp [Complex.add_im, Complex.mul_im, hw]
        _ = 0 := by rw [hq]; rfl)

end ATK.ZeroClasses.NewmanLogDerivativeWitness
#print axioms ATK.ZeroClasses.NewmanLogDerivativeWitness.preserve_real_zeros_of_log_sign
