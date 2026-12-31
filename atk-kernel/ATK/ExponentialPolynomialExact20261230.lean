import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace ATK.OSPolynomialClustering
theorem polynomial_absorb {m r C : ℝ} (hr : r < m) (hC : 0 ≤ C) (N : ℕ) :
    ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      C * (1+t)^N * Real.exp (-(m*t)) ≤ A * Real.exp (-(r*t)) := by
  let e := m-r
  have he : 0 < e := sub_pos.mpr hr
  refine ⟨C * ((N.factorial : ℝ) / e^N) * Real.exp e, ?_⟩
  intro t ht
  have hp : 0 < e^N := pow_pos he _
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hb := Real.pow_div_factorial_le_exp (x := e*(1+t)) (by positivity) N
  rw [mul_pow, div_le_iff₀ hf] at hb
  have hb' : (1+t)^N ≤ ((N.factorial : ℝ)/e^N) * Real.exp (e*(1+t)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    nlinarith only [hb]
  have hx : Real.exp (e*t) * Real.exp (-(m*t)) = Real.exp (-(r*t)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [e]
    ring
  calc
    C * (1+t)^N * Real.exp (-(m*t)) ≤ C * (((N.factorial : ℝ)/e^N) * Real.exp (e*(1+t))) * Real.exp (-(m*t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hC) (Real.exp_pos _).le
    _ = C * ((N.factorial : ℝ)/e^N) * Real.exp e * Real.exp (-(r*t)) := by
      rw [show e*(1+t)=e+e*t by ring, Real.exp_add]
      calc
        C * ((N.factorial : ℝ) / e^N * (Real.exp e * Real.exp (e*t))) * Real.exp (-(m*t)) =
            C * ((N.factorial : ℝ) / e^N) * Real.exp e * (Real.exp (e*t)*Real.exp (-(m*t))) := by ring
        _ = _ := by rw [hx]

theorem exact_rate_of_lower_rates {x y t m : ℝ}
    (h : ∀ r < m, x ≤ Real.exp (-(r*t))*y) :
    x ≤ Real.exp (-(m*t))*y := by
  let A : Set ℝ := {r | x ≤ Real.exp (-(r*t))*y}
  have hc : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have hsub : Set.Iio m ⊆ A := fun r hr => h r hr
  have hm : m ∈ closure (Set.Iio m) := by
    rw [closure_Iio]
    exact Set.mem_Iic.mpr (le_refl m)
  exact closure_minimal hsub hc hm

#print axioms polynomial_absorb
#print axioms exact_rate_of_lower_rates
end ATK.OSPolynomialClustering
