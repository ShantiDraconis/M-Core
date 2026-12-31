import ATK.OSTransferencia
import ATK.ExponentialPolynomialExact20261230
open scoped InnerProductSpace
namespace ATK.OSPolynomialClustering

theorem lacuna_OS_polynomial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) {m : ℝ}
    (hclu : ∀ f : V, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ t, 0 ≤ t →
      ‖D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f‖ ≤ C * (1+t)^N * Real.exp (-(m*t)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply exact_rate_of_lower_rates
  intro r hr
  have hclu' : ∀ f : V, ∃ C, ∀ s, 0 ≤ s →
      ‖D.B f (D.S s f) - D.B f D.Ω * D.B D.Ω f‖ ≤ C * Real.exp (-(r*s)) := by
    intro f
    obtain ⟨C,hC,N,hN⟩ := hclu f
    obtain ⟨A,hA⟩ := polynomial_absorb hr hC N
    exact ⟨A,fun s hs => (hN s hs).trans (hA s hs)⟩
  exact D.lacuna_OS hclu' w hw t ht

#print axioms polynomial_absorb
#print axioms exact_rate_of_lower_rates
#print axioms lacuna_OS_polynomial
end ATK.OSPolynomialClustering
