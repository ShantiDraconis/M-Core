import ATK.N7TerminalReplay
noncomputable section
namespace ClayRiemannProof.Fronteira
open Complex MeasureTheory
def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

/-- `H_t(z) = ∫₀^∞ e^{tu²} Φ(u) cos(zu) du`. -/
def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)

/-- A constante de de Bruijn–Newman: `Λ = inf {t | todos os zeros de H_t são reais}`. -/
def deBruijnNewman : ℝ := sInf {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}


def RodgersTao : Prop := 0 ≤ deBruijnNewman
def RH_iff_Lambda : Prop := RiemannHypothesis ↔ deBruijnNewman ≤ 0
end ClayRiemannProof.Fronteira
namespace ClayRiemannProof.Correcoes
theorem rh_iff_lambda_zero (hRT : Fronteira.RodgersTao) (h : Fronteira.RH_iff_Lambda) :
    RiemannHypothesis ↔ Fronteira.deBruijnNewman = 0 :=
  h.trans ⟨fun h' => le_antisymm h' hRT, fun h' => h'.le⟩

/-- **"Λ → 0⁻" não existe**: com Rodgers–Tao, `Λ < 0` é impossível. -/
theorem lambda_negativo_impossivel (hRT : Fronteira.RodgersTao) : ¬ Fronteira.deBruijnNewman < 0 :=
  not_lt.mpr hRT


end ClayRiemannProof.Correcoes
namespace ClayRiemannProof.Biblioteca
theorem lambda_com_rodgers_tao (hRT : Fronteira.RodgersTao) (h : Fronteira.RH_iff_Lambda) :
    (RiemannHypothesis ↔ Fronteira.deBruijnNewman = 0) ∧ ¬ Fronteira.deBruijnNewman < 0 :=
  ⟨Correcoes.rh_iff_lambda_zero hRT h, Correcoes.lambda_negativo_impossivel hRT⟩
end ClayRiemannProof.Biblioteca
namespace ATK.N7ClayBridgeReplay
open ClayRiemannProof.Fronteira
theorem Phi_eq (u : ℝ) : Phi u = ATK.ZeroClasses.PontesRH.Φ u := by
  unfold Phi ATK.ZeroClasses.PontesRH.Φ
  apply tsum_congr
  intro n
  congr 1
  congr 1
  ring
theorem H_eq (t : ℝ) (z : ℂ) : H t z = ATK.ZeroClasses.PontesRH.H t z := by
  simp only [H,ATK.ZeroClasses.PontesRH.H,Phi_eq]
theorem Lambda_eq : deBruijnNewman = ATK.ZeroClasses.PontesRH.ΛdBN := by
  unfold deBruijnNewman ATK.ZeroClasses.PontesRH.ΛdBN ATK.ZeroClasses.PontesRH.ZerosReais
  simp only [H_eq]
theorem bridge : RH_iff_Lambda := by
  unfold RH_iff_Lambda
  rw [Lambda_eq]
  exact ATK.N7TerminalReplay.standard_bridge
theorem original_consumer (hRT : RodgersTao) :
    (RiemannHypothesis ↔ deBruijnNewman = 0) ∧ ¬ deBruijnNewman < 0 :=
  ClayRiemannProof.Biblioteca.lambda_com_rodgers_tao hRT bridge
end ATK.N7ClayBridgeReplay
#print axioms ATK.N7ClayBridgeReplay.Phi_eq
#print axioms ATK.N7ClayBridgeReplay.H_eq
#print axioms ATK.N7ClayBridgeReplay.Lambda_eq
#print axioms ATK.N7ClayBridgeReplay.bridge
#print axioms ATK.N7ClayBridgeReplay.original_consumer
