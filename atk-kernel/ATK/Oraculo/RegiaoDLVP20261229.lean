import ATK.Oraculo.Pecas20261229
import ATK.DLVP.Regiao

/-!
# Oráculo: a região de de la Vallée Poussin (#446) na cadeia de RH (29/12/2026)

Troca a largura `1/(256·A T)` (`zAte_regiao`, polinomial em `T`) por `c/log(T+3)`
(`ATK.DLVP.regiao_dlvp`, `c > 0` existencial) na peça de altura limitada e no resíduo.

* `cDLVP`, `cDLVP_pos`, `zeta_ne_dlvp`: a constante escolhida e o enunciado.
* `zAte_dlvp`: `ZAte (1 − c/log(T+3)) T` para `T ≥ 0`.
* `ResiduoRHDLVP T`: faixa `1/2 < σ₀ < 1 − c/log(T+3)`; `rh_iff_residuo_dlvp`: RH ↔ resíduo em toda altura.
* `largura_dlvp_melhor`: para `T ≥ 1/(256 c)`, `1/(256·A T) ≤ c/log(T+3)`; a região nova contém a antiga.
* `largura_dlvp_tende_zero`: a largura nova é um zero com resto (tende a `0` com taxa `1/log`), não `0` exato.

A folha continua RH (`Re s = 1/2`); o resíduo continua equivalente a ela. O ganho é só na região provada.
-/

open Complex Filter Topology

namespace ATK.Oraculo.RegiaoDLVP

open ATK.Oraculo.Pecas

/-- A constante `c` de `regiao_dlvp`. -/
noncomputable def cDLVP : ℝ := Classical.choose ATK.DLVP.regiao_dlvp

theorem cDLVP_pos : 0 < cDLVP := (Classical.choose_spec ATK.DLVP.regiao_dlvp).1

theorem zeta_ne_dlvp {s : ℂ} (hs : s ≠ 1) (h : 1 - cDLVP / Real.log (|s.im| + 3) ≤ s.re) :
    riemannZeta s ≠ 0 :=
  (Classical.choose_spec ATK.DLVP.regiao_dlvp).2 s hs h

/-- Largura da região em altura `T`. -/
noncomputable def largura (T : ℝ) : ℝ := cDLVP / Real.log (T + 3)

theorem largura_pos {T : ℝ} (hT : 0 ≤ T) : 0 < largura T :=
  div_pos cDLVP_pos (Real.log_pos (by linarith))

/-- **Peça nova**: sem zeros com `Re s ≥ 1 − c/log(T+3)` e `|Im s| ≤ T`. -/
theorem zAte_dlvp {T : ℝ} (hT : 0 ≤ T) : ZAte (1 - largura T) T := by
  intro s hs hsT hz
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  refine zeta_ne_dlvp h1 (le_trans ?_ hs) hz
  have hl : 0 < Real.log (|s.im| + 3) := Real.log_pos (by linarith [abs_nonneg s.im])
  have hle : Real.log (|s.im| + 3) ≤ Real.log (T + 3) :=
    Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
  have : cDLVP / Real.log (T + 3) ≤ cDLVP / Real.log (|s.im| + 3) :=
    div_le_div_of_nonneg_left cDLVP_pos.le hl hle
  simp only [largura]; linarith

/-- Resíduo de RH em altura `T` depois da região de de la Vallée Poussin. -/
def ResiduoRHDLVP (T : ℝ) : Prop :=
  ∀ σ₀ : ℝ, 1 / 2 < σ₀ → σ₀ < 1 - largura T → ZAte σ₀ T

/-- **RH ↔ resíduo novo em toda altura** (o resíduo continua equivalente à folha). -/
theorem rh_iff_residuo_dlvp :
    RiemannHypothesis ↔ ∀ T : ℝ, 0 ≤ T → ResiduoRHDLVP T := by
  constructor
  · intro h T _ σ₀ hσ _ s hs _
    exact ATK.SubelosRH.Z_de_rh h hσ s hs
  · intro h
    refine ATK.SubelosRH.rh_iff_Z.mpr fun σ₀ hσ s hs => ?_
    have hT : 0 ≤ |s.im| := abs_nonneg _
    by_cases hlt : σ₀ < 1 - largura |s.im|
    · exact h |s.im| hT σ₀ hσ hlt s hs le_rfl
    · exact zAte_dlvp hT s (le_trans (not_lt.mp hlt) hs) le_rfl

/-- **Comparação**: a partir de `T₀ = 1/(256 c)`, a largura nova domina a antiga. -/
theorem largura_dlvp_melhor {T : ℝ} (hT0 : 0 ≤ T) (hT : 1 / (256 * cDLVP) ≤ T) :
    1 / (256 * ATK.ZetaRegiao.A T) ≤ largura T := by
  have hc := cDLVP_pos
  have hA : ATK.ZetaRegiao.A T = (9 + 4 * T) ^ 4 * (3 + 3 * T) := by
    simp [ATK.ZetaRegiao.A, abs_of_nonneg hT0]
  have hlog : Real.log (T + 3) ≤ 3 + 3 * T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T + 3); linarith
  have hlogpos : 0 < Real.log (T + 3) := Real.log_pos (by linarith)
  have h9 : 1 ≤ 256 * cDLVP * (9 + 4 * T) ^ 4 := by
    have h1 : 1 ≤ 256 * cDLVP * T := by
      rw [div_le_iff₀ (by positivity)] at hT; linarith
    have h2 : T ≤ (9 + 4 * T) ^ 4 := by
      have : (1 : ℝ) ≤ 9 + 4 * T := by linarith
      calc T ≤ 9 + 4 * T := by linarith
        _ = (9 + 4 * T) ^ 1 := (pow_one _).symm
        _ ≤ (9 + 4 * T) ^ 4 := pow_le_pow_right₀ this (by norm_num)
    nlinarith
  rw [hA, largura, div_le_div_iff₀ (by positivity) hlogpos]
  nlinarith

/-- A largura nova é um zero **com resto**: `c/log(T+3) → 0`, sem ser `0` exato. -/
theorem largura_dlvp_tende_zero : Tendsto largura atTop (𝓝 0) := by
  have h := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 3 tendsto_id))
  have e : largura = fun x => cDLVP * (Real.log (x + 3))⁻¹ := funext fun x => div_eq_mul_inv _ _
  rw [e]; simpa using h.inv_tendsto_atTop.const_mul cDLVP

end ATK.Oraculo.RegiaoDLVP
