import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# ATK — Energia compartilhada `H = F² + u G²` da linha RH (componentes comuns `C` de `𝒯(RH)`)

Proposta do titular (21/12/2026): `H(u,y) = F(u,y)² + u G(u,y)²` com
`F_y = G + 2u G_u` e `G_y = −2 F_u` (coordenada de desvio quadrático `u = t²`).

Formalização **pontual**: os valores de `F, G` e das suas derivadas num ponto são variáveis
reais; as relações entram como hipóteses; as derivadas de `H` entram pela regra do produto
escrita explicitamente. São identidades algébricas, válidas nas duas polaridades (existindo ou
não um zero fora da linha). Não decidem RH.

Correção registrada: a igualdade `det 𝒥 = 0 ⟺ F_u = G_u = 0` vale para `u > 0`; em `u = 0`
ela vira `F_u = 0` (e a hessiana degenera: `det ∇²H = 0`).
-/

namespace ATK.RHEnergyAlgebra

/-- Determinante da jacobiana `𝒥 = [[F_u, G + 2u G_u], [G_u, −2F_u]]`. -/
def detJ (u G Fu Gu : ℝ) : ℝ := Fu * (-2 * Fu) - (G + 2 * u * Gu) * Gu

theorem detJ_eq (u G Fu Gu : ℝ) : detJ u G Fu Gu = -2 * Fu ^ 2 - G * Gu - 2 * u * Gu ^ 2 := by
  unfold detJ; ring

/-- Invariante `K = F_u² + u G_u²`. -/
def K (u Fu Gu : ℝ) : ℝ := Fu ^ 2 + u * Gu ^ 2

/-- Na interseção (`G = 0`): `det 𝒥 = −2K`. -/
theorem detJ_intersecao (u Fu Gu : ℝ) : detJ u 0 Fu Gu = -2 * K u Fu Gu := by
  unfold detJ K; ring

theorem K_nonneg {u : ℝ} (hu : 0 ≤ u) (Fu Gu : ℝ) : 0 ≤ K u Fu Gu := by
  unfold K; positivity

/-- Sinal: `u ≥ 0` ⇒ `det 𝒥 ≤ 0` na interseção. -/
theorem detJ_nonpos {u : ℝ} (hu : 0 ≤ u) (Fu Gu : ℝ) : detJ u 0 Fu Gu ≤ 0 := by
  rw [detJ_intersecao]; linarith [K_nonneg hu Fu Gu]

/-- Igualdade (com `u > 0`): `det 𝒥 = 0 ⟺ F_u = G_u = 0` (zero múltiplo). -/
theorem detJ_zero_iff {u : ℝ} (hu : 0 < u) (Fu Gu : ℝ) :
    detJ u 0 Fu Gu = 0 ↔ Fu = 0 ∧ Gu = 0 := by
  rw [detJ_intersecao]
  unfold K
  constructor
  · intro h
    have h1 : Fu ^ 2 + u * Gu ^ 2 = 0 := by linarith
    have hF : Fu ^ 2 = 0 := by nlinarith [sq_nonneg Fu, mul_nonneg hu.le (sq_nonneg Gu)]
    have hG : u * Gu ^ 2 = 0 := by nlinarith [sq_nonneg Fu, mul_nonneg hu.le (sq_nonneg Gu)]
    refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hF, ?_⟩
    have : Gu ^ 2 = 0 := by
      rcases mul_eq_zero.mp hG with h | h
      · exact absurd h hu.ne'
      · exact h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · rintro ⟨rfl, rfl⟩; ring

/-! ## Derivadas de `H` pela regra do produto (valores pontuais) -/

/-- `H_u = 2F F_u + G² + 2u G G_u`. -/
def Hu (u F G Fu Gu : ℝ) : ℝ := 2 * F * Fu + G ^ 2 + 2 * u * G * Gu

/-- `H_y = 2F F_y + 2u G G_y`. -/
def Hy (u F G Fy Gy : ℝ) : ℝ := 2 * F * Fy + 2 * u * G * Gy

/-- `H_uu = 2F_u² + 2F F_uu + 4G G_u + 2u G_u² + 2u G G_uu`. -/
def Huu (u F G Fu Gu Fuu Guu : ℝ) : ℝ :=
  2 * Fu ^ 2 + 2 * F * Fuu + 4 * G * Gu + 2 * u * Gu ^ 2 + 2 * u * G * Guu

/-- `H_yy = 2F_y² + 2F F_yy + 2u G_y² + 2u G G_yy`. -/
def Hyy (u F G Fy Gy Fyy Gyy : ℝ) : ℝ :=
  2 * Fy ^ 2 + 2 * F * Fyy + 2 * u * Gy ^ 2 + 2 * u * G * Gyy

/-- `H_uy = 2F_y F_u + 2F F_uy + 2G G_y + 2u G_y G_u + 2u G G_uy`. -/
def Huy (u F G Fu Gu Fy Gy Fuy Guy : ℝ) : ℝ :=
  2 * Fy * Fu + 2 * F * Fuy + 2 * G * Gy + 2 * u * Gy * Gu + 2 * u * G * Guy

/-- Na interseção `F = G = 0`, o gradiente de `H` se anula (mínimo de energia zero). -/
theorem grad_zero (u Fu Gu Fy Gy : ℝ) : Hu u 0 0 Fu Gu = 0 ∧ Hy u 0 0 Fy Gy = 0 := by
  unfold Hu Hy; constructor <;> ring

/-- Hessiana na interseção, usando `F_y = G + 2u G_u` e `G_y = −2F_u` com `G = 0`. -/
theorem hessiana_intersecao (u Fu Gu Fuu Guu Fyy Gyy Fuy Guy : ℝ) :
    Huu u 0 0 Fu Gu Fuu Guu = 2 * K u Fu Gu ∧
    Hyy u 0 0 (0 + 2 * u * Gu) (-2 * Fu) Fyy Gyy = 8 * u * K u Fu Gu ∧
    Huy u 0 0 Fu Gu (0 + 2 * u * Gu) (-2 * Fu) Fuy Guy = 0 := by
  unfold Huu Hyy Huy K
  refine ⟨by ring, by ring, by ring⟩

/-- `det ∇²H = 16 u K²` na interseção. -/
theorem det_hessiana (u Fu Gu : ℝ) :
    (2 * K u Fu Gu) * (8 * u * K u Fu Gu) - 0 ^ 2 = 16 * u * K u Fu Gu ^ 2 := by ring

/-- `tr ∇²H = 2K(1 + 4u)` na interseção. -/
theorem tr_hessiana (u Fu Gu : ℝ) :
    2 * K u Fu Gu + 8 * u * K u Fu Gu = 2 * K u Fu Gu * (1 + 4 * u) := by ring

/-- Em `u = 0` a hessiana degenera. -/
theorem det_hessiana_u_zero (Fu Gu : ℝ) : 16 * 0 * K 0 Fu Gu ^ 2 = 0 := by ring

/-- Exemplo numérico do titular: `u = 0,245`, `K = 3` ⇒ autovalores `6` e `5,88`,
`det 𝒥 = −6`, `det ∇²H = 35,28`. -/
theorem exemplo_numerico :
    (2 : ℝ) * 3 = 6 ∧ (8 : ℝ) * 0.245 * 3 = 5.88 ∧ (-2 : ℝ) * 3 = -6 ∧
    (16 : ℝ) * 0.245 * 3 ^ 2 = 35.28 := by
  norm_num


/-! ## Modelo espectral finito de três polos `w₁ = 1`, `w₂,₃ = a ± ib` (componente `C` de `𝒯_RH`)

`S_n = 1 + (a+ib)ⁿ + (a−ib)ⁿ`, escrito em partes reais. Identidade de Vandermonde para
`A₃ = (S_{i+j+1})`: `det A₃ = −4b²(a²+b²)((1−a)²+b²)²`. Logo, neste modelo, `det A₃ = 0 ⟺ b = 0`
(com `a² + b² ≠ 0` e `(a,b) ≠ (1,0)`) e `det A₃ < 0 ⟺ b ≠ 0`. É um modelo hipotético, não o
espectro de Ξ. -/

def S1 (a _b : ℝ) : ℝ := 1 + 2 * a
def S2 (a b : ℝ) : ℝ := 1 + 2 * a ^ 2 - 2 * b ^ 2
def S3 (a b : ℝ) : ℝ := 1 + 2 * a ^ 3 - 6 * a * b ^ 2
def S4 (a b : ℝ) : ℝ := 1 + 2 * a ^ 4 - 12 * a ^ 2 * b ^ 2 + 2 * b ^ 4
def S5 (a b : ℝ) : ℝ := 1 + 2 * a ^ 5 - 20 * a ^ 3 * b ^ 2 + 10 * a * b ^ 4

/-- `det A₃` pela regra de Sarrus. -/
def detA3 (a b : ℝ) : ℝ :=
  S1 a b * (S3 a b * S5 a b - S4 a b * S4 a b) - S2 a b * (S2 a b * S5 a b - S4 a b * S3 a b) +
    S3 a b * (S2 a b * S4 a b - S3 a b * S3 a b)

/-- **Fatoração de Vandermonde** no modelo de três polos. -/
theorem detA3_vandermonde (a b : ℝ) :
    detA3 a b = -4 * b ^ 2 * (a ^ 2 + b ^ 2) * ((1 - a) ^ 2 + b ^ 2) ^ 2 := by
  unfold detA3 S1 S2 S3 S4 S5; ring

/-- Sinal: `det A₃ ≤ 0` sempre neste modelo. -/
theorem detA3_nonpos (a b : ℝ) : detA3 a b ≤ 0 := by
  rw [detA3_vandermonde]
  have : 0 ≤ 4 * b ^ 2 * (a ^ 2 + b ^ 2) * ((1 - a) ^ 2 + b ^ 2) ^ 2 := by positivity
  linarith

/-- Com `b ≠ 0`, `det A₃ < 0`: o par complexo deixa assinatura negativa. -/
theorem detA3_neg {a b : ℝ} (hb : b ≠ 0) : detA3 a b < 0 := by
  rw [detA3_vandermonde]
  have h1 : 0 < b ^ 2 := by positivity
  have h2 : 0 < a ^ 2 + b ^ 2 := by positivity
  have h3 : 0 < ((1 - a) ^ 2 + b ^ 2) ^ 2 := by positivity
  have : 0 < 4 * b ^ 2 * (a ^ 2 + b ^ 2) * ((1 - a) ^ 2 + b ^ 2) ^ 2 := by positivity
  linarith

/-- Com `b = 0`, `det A₃ = 0`. -/
theorem detA3_real (a : ℝ) : detA3 a 0 = 0 := by
  rw [detA3_vandermonde]; ring

/-- Exemplo do titular: `a = 1/2`, `b = 1/4` ⇒ `det A₃ = −125/16384 ≈ −0,00762939`. -/
theorem detA3_exemplo : detA3 (1 / 2) (1 / 4) = -125 / 16384 := by
  rw [detA3_vandermonde]; norm_num

end ATK.RHEnergyAlgebra

#print axioms ATK.RHEnergyAlgebra.detJ_intersecao
#print axioms ATK.RHEnergyAlgebra.detJ_nonpos
#print axioms ATK.RHEnergyAlgebra.detJ_zero_iff
#print axioms ATK.RHEnergyAlgebra.hessiana_intersecao
#print axioms ATK.RHEnergyAlgebra.det_hessiana
#print axioms ATK.RHEnergyAlgebra.exemplo_numerico
#print axioms ATK.RHEnergyAlgebra.detA3_vandermonde
#print axioms ATK.RHEnergyAlgebra.detA3_neg
