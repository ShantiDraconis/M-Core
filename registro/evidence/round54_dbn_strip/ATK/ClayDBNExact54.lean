import ATK.N7ClayBridgeReplay
import ATK.N6TerminalReplay
open Complex Filter Topology Metric Set Polynomial
noncomputable section
namespace ClayRiemannProof.Fronteira
def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
def H0_eh_xi : Prop := ∀ z : ℂ, H 0 z = xi (1 / 2 + I * z / 2) / 8
end ClayRiemannProof.Fronteira
namespace ClayRiemannProof.Parametro
open Fronteira
def DeBruijnFaixa : Prop :=
  ∀ Δ : ℝ, 0 ≤ Δ → (∀ z : ℂ, H 0 z = 0 → |z.im| ≤ Δ) →
    ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, H t z = 0 → z.im ^ 2 ≤ max (Δ ^ 2 - 2 * t) 0

/-- **`Λ ≤ Δ²/2`** a partir da faixa que encolhe. -/
theorem lambda_le_de_faixa (hdB : DeBruijnFaixa) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ z : ℂ, H 0 z = 0 → |z.im| ≤ Δ) : deBruijnNewman ≤ Δ ^ 2 / 2 := by
  have hmem : Δ ^ 2 / 2 ∈ {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0} := by
    intro z hz
    have h1 := hdB Δ hΔ h (Δ ^ 2 / 2) (by positivity) z hz
    have h2 : max (Δ ^ 2 - 2 * (Δ ^ 2 / 2)) 0 = 0 := by
      rw [show Δ ^ 2 - 2 * (Δ ^ 2 / 2) = 0 by ring, max_self]
    rw [h2] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  unfold deBruijnNewman
  by_cases hb : BddBelow {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}
  · exact csInf_le hb hmem
  · rw [Real.sInf_of_not_bddBelow hb]
    positivity

/-- **Do resíduo de `ξ` à faixa de `H₀`**: se todo zero de `ξ` tem `|Re ρ − ½| ≤ b`, todo zero de `H₀` tem
`|Im z| ≤ 2b` (`z` e `s = ½ + iz/2`). -/
theorem faixa_de_xi (hH0 : H0_eh_xi) {b : ℝ} (h : ∀ s : ℂ, Fronteira.xi s = 0 → |s.re - 1 / 2| ≤ b) :
    ∀ z : ℂ, H 0 z = 0 → |z.im| ≤ 2 * b := by
  intro z hz
  rw [hH0] at hz
  have hx : Fronteira.xi (1 / 2 + I * z / 2) = 0 := by
    rcases div_eq_zero_iff.mp hz with h' | h'
    · exact h'
    · norm_num at h'
  have h1 := h _ hx
  have hre : (1 / 2 + I * z / 2 : ℂ).re - 1 / 2 = -(z.im / 2) := by
    simp only [add_re, div_ofNat_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    ring
  rw [hre, abs_neg, abs_div, abs_two] at h1
  linarith

/-- **`Λ ≤ 2b²`**: o resíduo máximo `b` dos zeros de `ξ` controla `Λ`. -/
theorem lambda_le_dois_b2 (hH0 : H0_eh_xi) (hdB : DeBruijnFaixa) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℂ, Fronteira.xi s = 0 → |s.re - 1 / 2| ≤ b) : deBruijnNewman ≤ 2 * b ^ 2 := by
  have h1 := lambda_le_de_faixa hdB (by linarith : (0 : ℝ) ≤ 2 * b) (faixa_de_xi hH0 h)
  calc deBruijnNewman ≤ (2 * b) ^ 2 / 2 := h1
    _ = 2 * b ^ 2 := by ring


theorem zeros_na_faixa {s : ℂ} (hs : Fronteira.xi s = 0) : |s.re - 1 / 2| < 1 / 2 := by
  have hs' : ATK.BaseRiemannXi.riemannXi s = 0 := by
    convert hs using 1
    unfold Fronteira.xi ATK.BaseRiemannXi.riemannXi
    ring
  have hh := ATK.BaseRiemannXi.riemannXi_zero_mem_strip hs'
  rw [abs_lt]
  constructor <;> linarith [hh.1,hh.2]
theorem de_bruijn_meio (hH0 : H0_eh_xi) (hdB : DeBruijnFaixa) : deBruijnNewman ≤ 1 / 2 := by
  have h1 := lambda_le_dois_b2 hH0 hdB (by norm_num : (0 : ℝ) ≤ 1 / 2) fun s hs => (zeros_na_faixa hs).le
  calc deBruijnNewman ≤ 2 * (1 / 2) ^ 2 := h1
    _ = 1 / 2 := by norm_num


end ClayRiemannProof.Parametro
namespace ATK.ClayDBNExact54
open ClayRiemannProof.Fronteira
open ATK.N6HistoricalCentered ATK.N6RealApproximants ATK.ZeroClasses.Canonico ATK.BaseRiemannXi

theorem xi_eq (s : ℂ) : ClayRiemannProof.Fronteira.xi s = riemannXi s := by
  unfold ClayRiemannProof.Fronteira.xi riemannXi
  ring

theorem H0_exact : H0_eh_xi := by
  intro z
  rw [ATK.N7ClayBridgeReplay.H_eq, ATK.TransporteDBN.H_escala, zero_div, ATK.DBN.H_zero, ATK.XiTP.gXi, xi_eq]
  rw [show (1 / 2 : ℂ) + z / 2 * I = 1 / 2 + I * z / 2 by ring]
  ring

end ATK.ClayDBNExact54
#print axioms ATK.ClayDBNExact54.H0_exact
#print axioms ClayRiemannProof.Parametro.de_bruijn_meio

