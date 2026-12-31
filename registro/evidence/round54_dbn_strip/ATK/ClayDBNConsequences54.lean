import ATK.ClayDBNRange54
open Complex
noncomputable section
namespace ClayRiemannProof.Parametro
open Fronteira
theorem residuo_de_lambda (hH0 : H0_eh_xi) (hdB : DeBruijnFaixa) {b : ℝ} (hb : 0 ≤ b)
    (hΛ : 2 * b ^ 2 < deBruijnNewman) : ∃ s : ℂ, Fronteira.xi s = 0 ∧ b < |s.re - 1 / 2| := by
  by_contra hne
  have h' : ∀ s : ℂ, Fronteira.xi s = 0 → |s.re - 1 / 2| ≤ b := fun s hs =>
    le_of_not_gt fun hlt => hne ⟨s, hs, hlt⟩
  exact absurd (lambda_le_dois_b2 hH0 hdB hb h') (not_le.mpr hΛ)

end ClayRiemannProof.Parametro
namespace ATK.ClayDBNExact54
open ClayRiemannProof.Fronteira ClayRiemannProof.Parametro

theorem Lambda_le_from_zero_strip {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℂ, ClayRiemannProof.Fronteira.xi s = 0 → |s.re - 1/2| ≤ b) :
    deBruijnNewman ≤ 2*b^2 :=
  lambda_le_dois_b2 H0_exact standard_strip_general hb (by simpa using h)

theorem actual_exterior_zero_if_Lambda_large {b : ℝ} (hb : 0 ≤ b)
    (h : 2*b^2 < deBruijnNewman) :
    ∃ s : ℂ, ATK.BaseRiemannXi.riemannXi s = 0 ∧ b < |s.re - 1/2| := by
  obtain ⟨s,hs,hb'⟩ := residuo_de_lambda H0_exact standard_strip_general hb (by simpa using h)
  exact ⟨s, by simpa only [xi_eq] using hs, hb'⟩

#print axioms Lambda_le_from_zero_strip
#print axioms actual_exterior_zero_if_Lambda_large
#print axioms ClayRiemannProof.Parametro.residuo_de_lambda
#print axioms ClayRiemannProof.Parametro.lambda_le_de_faixa
#print axioms ClayRiemannProof.Parametro.faixa_de_xi
#print axioms ClayRiemannProof.Parametro.lambda_le_dois_b2
#print axioms ClayRiemannProof.Parametro.zeros_na_faixa
#print axioms ATK.N7ClayBridgeReplay.H_eq
#print axioms ATK.TransporteDBN.H_escala
#print axioms ATK.N6TerminalReplay.H0_normalized_product
#print axioms ATK.CalorFaixa.raizes_iter
end ATK.ClayDBNExact54
