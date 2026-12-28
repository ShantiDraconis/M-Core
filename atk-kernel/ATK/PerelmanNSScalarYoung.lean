import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact scalar Young constant for the historical Perelman-like NS program.
These are scalar inequalities, not a bound on the actual vorticity stretching. -/
namespace ATK.PerelmanNSScalarYoung

theorem sharp_young (C u v ε : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hε : 0 < ε) :
    C * u * v^3 ≤ ε * v^4 + 27*C^4*u^4/(256*ε^3) := by
  have hd : 0 < 256 * ε^3 := by positivity
  apply (le_div_iff₀ hd).mp (show C*u*v^3 ≤
      (256*ε^3*(ε*v^4) + 27*C^4*u^4)/(256*ε^3) by
    apply (le_div_iff₀ hd).mpr
    have hab : 0 ≤ (4*ε*v-3*C*u)^2 *
        (3*(4*ε*v)^2+2*(4*ε*v)*(3*C*u)+(3*C*u)^2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith only [hab]) |> fun hh => ?_
  have he : (256 * ε^3 * (ε*v^4) + 27*C^4*u^4) / (256*ε^3) =
      ε*v^4 + 27*C^4*u^4/(256*ε^3) := by
    field_simp
  exact (le_div_iff₀ hd).mpr hh |> fun h => he ▸ h

/-- Half-viscosity absorption for the scalar variables u,v. -/
theorem half_viscosity (C u v ν : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hν : 0 < ν) :
    C*u*v^3 ≤ (ν/2)*v^4 + (27*C^4/(32*ν^3))*u^4 := by
  have h := sharp_young C u v (ν/2) hC hu hv (by positivity)
  convert h using 1
  field_simp
  <;> ring

/-- At the illustrative viscosity ν=1/100, the exact residual coefficient. -/
theorem example_constant (C : ℝ) :
    27*C^4/(32*(1/100 : ℝ)^3) = 843750*C^4 := by norm_num <;> ring

/-- With y=t⁴ and z=v⁴ the classical cubic loss and desired linear loss
follow from the very same sharp inequality; only the input exponent changes. -/
theorem cubic_loss (C t v ν : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hν : 0 < ν) :
    C*t^3*v^3 ≤ (ν/2)*v^4 + (27*C^4/(32*ν^3))*(t^4)^3 := by
  have h := half_viscosity C (t^3) v ν hC (by positivity) hv hν
  convert h using 1 <;> ring

theorem linear_loss (C t v ν : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hν : 0 < ν) :
    C*t*v^3 ≤ (ν/2)*v^4 + (27*C^4/(32*ν^3))*t^4 :=
  half_viscosity C t v ν hC ht hv hν

theorem sharp_at (C u ε : ℝ) (hε : 0 < ε) :
    C*u*(3*C*u/(4*ε))^3 =
      ε*(3*C*u/(4*ε))^4 + 27*C^4*u^4/(256*ε^3) := by
  field_simp
  <;> ring

end ATK.PerelmanNSScalarYoung
#print axioms ATK.PerelmanNSScalarYoung.sharp_young
#print axioms ATK.PerelmanNSScalarYoung.half_viscosity
#print axioms ATK.PerelmanNSScalarYoung.example_constant

#print axioms ATK.PerelmanNSScalarYoung.cubic_loss
#print axioms ATK.PerelmanNSScalarYoung.linear_loss
#print axioms ATK.PerelmanNSScalarYoung.sharp_at
