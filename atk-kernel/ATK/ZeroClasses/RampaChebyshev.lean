import Mathlib

/-!
# A álgebra finita das duas rampas de primos

Trazido de `ShantiDraconis/atk-riemann-public@bf27d015` (`research/branch-inventory-and-ramp/RampAlgebra.lean`,
21/11/2026), do próprio projeto. Liga o peso `x/n − 1` da rampa ao peso `1 − n/x` da soma suavizada
`Ssm` de `ATK.ZeroClasses.ChebyshevSuave`: o termo extra é o valor de `∫ t in n..x, (1 − n/t)/t²`.
A avaliação da integral e a troca de soma por integral (`R(x) = S(x) + 2x ∫₁ˣ S(t)/t² dt`) seguem
como obrigações separadas.
-/

namespace ATK.ZeroClasses.RampaChebyshev

theorem ramp_term (x n : ℝ) (hx : x ≠ 0) (hn : n ≠ 0) :
    x / n - 1 =
      (1 - n / x) + 2 * x * (1 / (2 * n) - 1 / x + n / (2 * x ^ 2)) := by
  field_simp [hx, hn] <;> ring

theorem ramp_weighted_sum {ι : Type*} (indices : Finset ι)
    (weight location : ι → ℝ) (x : ℝ) (hx : x ≠ 0)
    (hn : ∀ i ∈ indices, location i ≠ 0) :
    (∑ i ∈ indices, weight i * (x / location i - 1)) =
      ∑ i ∈ indices,
        weight i * ((1 - location i / x) +
          2 * x * (1 / (2 * location i) - 1 / x + location i / (2 * x ^ 2))) := by
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun t : ℝ => weight i * t) (ramp_term x (location i) hx (hn i hi))

end ATK.ZeroClasses.RampaChebyshev

#print axioms ATK.ZeroClasses.RampaChebyshev.ramp_term
#print axioms ATK.ZeroClasses.RampaChebyshev.ramp_weighted_sum
