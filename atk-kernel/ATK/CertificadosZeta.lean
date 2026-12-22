import ATK.ZerosTruncados
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Certificados (A), (B), (C): zero e infinito preservados

**(A) — kernel, fechado.** Em `s = 1`, `s − 1 → 0` e `‖ζ(s)‖ → ∞` (`norm_zeta_tendsto_atTop`), e o
produto `0 · ∞` tem limite `1` (`residuo_um`, da Mathlib `riemannZeta_residue_one`). É a regra de
L'Hôpital por ordens: `ord(s−1) = 1`, `ord ζ = −1`, soma `0`, limite = produto dos coeficientes
líderes `1 · 1`.

**(B) — certificado externo (Arb), lacuna de kernel registrada.** `PrimeiroZero`: existe
exatamente um zero de `ζ` na faixa com `0 < Im ≤ 14,5`; ele está na linha, é simples e tem
`14,13 < Im < 14,14`. Arb (python-flint 0.9.0, 200 bits): `N(14,5) = 1` (contagem de Turing, com
multiplicidade) e `Z(14,13) < 0 < Z(14,14)` com `|Im Z| ≤ 1e-58` (troca de sinal da função de Hardy
⇒ zero na linha). Arquivo: `registro/certificados_arb/zeta_ABC_20261222.json`.
Lacuna exata: o kernel não tem avaliação certificada de `n^{-s}` (exp/cos/sin em argumentos não
racionais) nem a contagem `N(T)`; o estado é VERIFICATION_REQUIRED.

**(C) — certificado externo (Arb) + parte de kernel.** `ZeroP50Certificado c r m`: existe `z` com
`‖z − c‖ < r`, `P₅₀(z) = 0`, e `‖ζ(w)‖ ≥ m` para todo `w` com `‖w − c‖ < r`. Arb: `c ≈
0,7516841373 + 14,0513808540 i`, `r = 10⁻⁶`; Rouché (`|P(c)| + sup|P''|·r²/2 < r·|P'(c)|`) dá um
único zero simples de `P₅₀` no disco; `|ζ| ≥ 0,189` no disco. Do kernel: `cauda_C` — nesse zero
`T₅₀ = ζ − P₅₀ = ζ`, `‖T₅₀‖ ≥ m > 0`, e o ponto está fora da linha. O zero do truncamento não é zero
de `ζ`: a cauda é que o carrega.
-/

open Complex Filter Topology

namespace ATK.CertificadosZeta

open ATK.ZerosTruncados

/-! ## (A) -/

/-- **(A)** `(s − 1) ζ(s) → 1` em `s → 1`. -/
theorem residuo_um :
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one

/-- O fator `s − 1` tende a `0` (o "zero" do produto). -/
theorem fator_zero : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
  have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 0) := by
    rw [← sub_self (1 : ℂ)]
    exact tendsto_id.sub tendsto_const_nhds
  exact this.mono_left nhdsWithin_le_nhds

/-- O fator `ζ` tende a `∞` em norma (o "infinito" do produto). -/
theorem norm_zeta_tendsto_atTop :
    Tendsto (fun s => ‖riemannZeta s‖) (𝓝[≠] 1) atTop := by
  have h1 : Tendsto (fun s => ‖(s - 1) * riemannZeta s‖) (𝓝[≠] 1) (𝓝 1) := by
    simpa using residuo_um.norm
  have h2 : Tendsto (fun s : ℂ => ‖s - 1‖⁻¹) (𝓝[≠] 1) atTop :=
    (tendsto_norm_sub_self_nhdsNE (1 : ℂ)).inv_tendsto_nhdsGT_zero
  have h3 := h1.pos_mul_atTop one_pos h2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)
  rw [norm_mul]; field_simp

/-- **(A) completo**: `0 · ∞ → 1` em `s = 1`, com os dois fatores preservados. -/
theorem zero_vezes_infinito :
    Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) ∧
    Tendsto (fun s => ‖riemannZeta s‖) (𝓝[≠] 1) atTop ∧
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  ⟨fator_zero, norm_zeta_tendsto_atTop, residuo_um⟩

/-! ## (B) -/

/-- **(B)** Enunciado do primeiro zero: único na faixa até altura `14,5`, na linha, simples. -/
def PrimeiroZero : Prop :=
  ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ 14.13 < ρ.im ∧ ρ.im < 14.14 ∧
    deriv riemannZeta ρ ≠ 0 ∧
    ∀ σ : ℂ, riemannZeta σ = 0 → 0 < σ.re → σ.re < 1 → 0 < σ.im → σ.im ≤ 14.5 → σ = ρ

/-! ## (C) -/

/-- **(C)** Enunciado do certificado do zero de `P₅₀`. -/
def ZeroP50Certificado (c : ℂ) (r m : ℝ) : Prop :=
  ∃ z : ℂ, ‖z - c‖ < r ∧ P 50 z = 0 ∧ ∀ w : ℂ, ‖w - c‖ < r → m ≤ ‖riemannZeta w‖

/-- Centro e raio usados no certificado Arb (aproximação racional do centro). -/
noncomputable def cC : ℂ := ⟨0.751684137309331745956523258736607360598,
  14.05138085404309015895845486811116455138⟩

/-- **(C), parte de kernel**: dado o certificado, o zero do truncamento não é zero de `ζ`:
a cauda `T₅₀ = ζ − P₅₀` vale `ζ` ali, tem norma `≥ m`, e o ponto está fora da linha. -/
theorem cauda_C {c : ℂ} {r m : ℝ} (hm : 0 < m) (hre : 1 / 2 + r ≤ c.re)
    (h : ZeroP50Certificado c r m) :
    ∃ z : ℂ, P 50 z = 0 ∧ T 50 z = riemannZeta z ∧ m ≤ ‖T 50 z‖ ∧ riemannZeta z ≠ 0 ∧
      z.re ≠ 1 / 2 := by
  obtain ⟨z, hz, hP, hζ⟩ := h
  have hT := cauda_no_zero hP
  have hmz := hζ z hz
  refine ⟨z, hP, hT, hT ▸ hmz, fun h0 => by rw [h0, norm_zero] at hmz; linarith, ?_⟩
  intro hzre
  have : |z.re - c.re| < r := by
    calc |z.re - c.re| = |(z - c).re| := by simp
      _ ≤ ‖z - c‖ := abs_re_le_norm _
      _ < r := hz
  rw [abs_lt] at this
  linarith

/-- O centro usado satisfaz a condição de distância à linha com `r = 10⁻⁶`. -/
theorem cC_longe_da_linha : 1 / 2 + (1e-6 : ℝ) ≤ cC.re := by
  simp only [cC]; norm_num

end ATK.CertificadosZeta

#print axioms ATK.CertificadosZeta.residuo_um
#print axioms ATK.CertificadosZeta.norm_zeta_tendsto_atTop
#print axioms ATK.CertificadosZeta.zero_vezes_infinito
#print axioms ATK.CertificadosZeta.cauda_C
#print axioms ATK.CertificadosZeta.cC_longe_da_linha
