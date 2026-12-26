import ATK.ZeroClasses.PontesRH
import ATK.DeBruijnNewman
import ATK.DBNFechado

/-!
# Transporte entre as duas formalizações de de Bruijn–Newman

`ATK.ZeroClasses.PontesRH` usa a normalização padrão (Rodgers–Tao):
`Φ(u) = Σ (2π²n⁴e^{9u} − 3πn²e^{5u}) e^{−πn²e^{4u}}`. `ATK.DBN` usa `ATK.XiPhi.Phi`, na escala `e^{2u}`.
Aqui se prova `Φ(u) = Phi(2u)/2`, `H_t(z) = H^{DBN}_{t/4}(z/2)/4`, `ZerosReais t ↔ t/4 ∈ DBN.S` e
`ΛdBN = 4·DBN.Lambda`. Com isso as pontes publicadas de `PontesRH` passam a ser equivalentes às obrigações
de `ATK.DBN`, e as folhas em aberto ficam as de `ATK.DBN` (`S ≠ ∅`, `S` limitado inferiormente, `S` fechado
para cima). Nenhuma delas é provada aqui.
-/

namespace ATK.TransporteDBN

open MeasureTheory Set
open scoped Pointwise

theorem Phi_escala (u : ℝ) : ATK.ZeroClasses.PontesRH.Φ u = ATK.XiPhi.Phi (2 * u) / 2 := by
  unfold ATK.ZeroClasses.PontesRH.Φ ATK.XiPhi.Phi
  rw [div_eq_mul_inv, ← tsum_mul_right]
  congr 1
  funext n
  simp only [ATK.XiPhi.phiT, ATK.XiPhi.hT, ATK.XiPhi.cN]
  have e4 : Real.exp (2 * (2 * u)) = Real.exp (4 * u) := by congr 1; ring
  have e9 : Real.exp (9 * u) = Real.exp (4 * u) * Real.exp (4 * u) * Real.exp u := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e5 : Real.exp (5 * u) = Real.exp (4 * u) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : Real.exp (2 * u / 2 - Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) =
      Real.exp u * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e4, e1, e9, e5]
  ring

/-- Integrando auxiliar na escala de `ATK.DBN`. -/
noncomputable def gT (t : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  ((ATK.DBN.peso (t / 4) v : ℝ) : ℂ) * Complex.cos (z / 2 * v) / 2

theorem H_escala (t : ℝ) (z : ℂ) :
    ATK.ZeroClasses.PontesRH.H t z = ATK.DBN.H (t / 4) (z / 2) / 4 := by
  have hg : ∀ u : ℝ, ((Real.exp (t * u ^ 2) * ATK.ZeroClasses.PontesRH.Φ u : ℝ) : ℂ) *
      Complex.cos (z * u) = gT t z (2 * u) := by
    intro u
    simp only [gT, ATK.DBN.peso, Phi_escala]
    have e1 : t / 4 * (2 * u) ^ 2 = t * u ^ 2 := by ring
    have e2 : z / 2 * ((2 * u : ℝ) : ℂ) = z * u := by push_cast; ring
    rw [e1, e2]
    push_cast
    ring
  unfold ATK.ZeroClasses.PontesRH.H ATK.DBN.H
  simp only [hg]
  rw [integral_comp_mul_left_Ioi (gT t z) 0 (by norm_num : (0 : ℝ) < 2), mul_zero]
  simp only [gT]
  rw [integral_div, Complex.real_smul]
  push_cast
  ring

theorem zerosReais_iff (t : ℝ) : ATK.ZeroClasses.PontesRH.ZerosReais t ↔ t / 4 ∈ ATK.DBN.S := by
  unfold ATK.ZeroClasses.PontesRH.ZerosReais
  simp only [H_escala]
  show (∀ z : ℂ, ATK.DBN.H (t / 4) (z / 2) / 4 = 0 → z.im = 0) ↔ ∀ z : ℂ, ATK.DBN.H (t / 4) z = 0 → z.im = 0
  constructor
  · intro h w hw
    have h2 := h (2 * w) (by rw [show 2 * w / 2 = w by ring, hw, zero_div])
    simpa using h2
  · intro h z hz
    have hz' : ATK.DBN.H (t / 4) (z / 2) = 0 := by
      rcases div_eq_zero_iff.mp hz with h1 | h1
      · exact h1
      · norm_num at h1
    have h2 := h (z / 2) hz'
    simpa using h2

theorem conjunto_eq : {t : ℝ | ATK.ZeroClasses.PontesRH.ZerosReais t} = (fun t : ℝ => t / 4) ⁻¹' ATK.DBN.S := by
  ext t; exact zerosReais_iff t

theorem conjunto_eq_smul : {t : ℝ | ATK.ZeroClasses.PontesRH.ZerosReais t} = (4 : ℝ) • ATK.DBN.S := by
  ext t
  show ATK.ZeroClasses.PontesRH.ZerosReais t ↔ _
  rw [zerosReais_iff, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (4 : ℝ) ≠ 0),
    smul_eq_mul, div_eq_inv_mul]

/-- **`Λ` padrão = 4 · `ATK.DBN.Lambda`.** -/
theorem Lambda_escala : ATK.ZeroClasses.PontesRH.ΛdBN = 4 * ATK.DBN.Lambda := by
  unfold ATK.ZeroClasses.PontesRH.ΛdBN ATK.DBN.Lambda
  rw [conjunto_eq_smul, Real.sInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), smul_eq_mul]

theorem isClosed_zerosReais : IsClosed {t : ℝ | ATK.ZeroClasses.PontesRH.ZerosReais t} := by
  rw [conjunto_eq]; exact ATK.DBNF.isClosed_S.preimage (continuous_id.div_const 4)

theorem zerosReais_zero_iff : ATK.ZeroClasses.PontesRH.ZerosReais 0 ↔ RiemannHypothesis := by
  rw [zerosReais_iff, zero_div]; exact ATK.DBN.rh_iff_zero_mem.symm

theorem H_differentiable (t : ℝ) : Differentiable ℂ (ATK.ZeroClasses.PontesRH.H t) := by
  have h : ATK.ZeroClasses.PontesRH.H t = fun z => ATK.DBN.H (t / 4) (z / 2) / 4 := funext (H_escala t)
  rw [h]
  exact ((ATK.DBN.H_differentiable (t / 4)).comp (differentiable_id.div_const 2)).div_const 4

theorem bddBelow_iff : BddBelow {t : ℝ | ATK.ZeroClasses.PontesRH.ZerosReais t} ↔ BddBelow ATK.DBN.S := by
  rw [conjunto_eq_smul]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b / 4, fun s hs => ?_⟩
    have := hb (Set.smul_mem_smul_set hs)
    rw [smul_eq_mul] at this; linarith
  · rintro ⟨b, hb⟩
    refine ⟨4 * b, fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hx
    have := hb hs
    show 4 * b ≤ 4 * s
    linarith

theorem nonempty_iff : (∃ t, ATK.ZeroClasses.PontesRH.ZerosReais t) ↔ ATK.DBN.S.Nonempty := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t / 4, (zerosReais_iff t).1 ht⟩
  · rintro ⟨s, hs⟩; exact ⟨4 * s, (zerosReais_iff _).2 (by rwa [mul_div_cancel_left₀ s (by norm_num : (4:ℝ) ≠ 0)])⟩

theorem mono_iff : (∀ t s : ℝ, t ≤ s → ATK.ZeroClasses.PontesRH.ZerosReais t →
    ATK.ZeroClasses.PontesRH.ZerosReais s) ↔ (∀ s ∈ ATK.DBN.S, ∀ t, s ≤ t → t ∈ ATK.DBN.S) := by
  constructor
  · intro h s hs t hst
    have := h (4 * s) (4 * t) (by linarith)
      ((zerosReais_iff _).2 (by rwa [mul_div_cancel_left₀ s (by norm_num : (4:ℝ) ≠ 0)]))
    rwa [zerosReais_iff, mul_div_cancel_left₀ t (by norm_num : (4:ℝ) ≠ 0)] at this
  · intro h t s hts ht
    rw [zerosReais_iff] at ht ⊢
    exact h _ ht _ (by linarith)

/-- Ponte de de Bruijn–Newman (normalização padrão) ⟺ a mesma afirmação para `ATK.DBN`. -/
theorem ponteDBN_iff : ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman ↔
    (RiemannHypothesis ↔ ATK.DBN.Lambda ≤ 0) := by
  unfold ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman
  have h : 4 * ATK.DBN.Lambda ≤ 0 ↔ ATK.DBN.Lambda ≤ 0 := by constructor <;> intro h <;> linarith
  rw [Lambda_escala, h]

/-- Rodgers–Tao (normalização padrão) ⟺ `0 ≤ ATK.DBN.Lambda`. -/
theorem rodgersTao_iff : ATK.ZeroClasses.PontesRH.PonteRodgersTao ↔ 0 ≤ ATK.DBN.Lambda := by
  unfold ATK.ZeroClasses.PontesRH.PonteRodgersTao
  rw [Lambda_escala]; constructor <;> intro h <;> linarith

/-- Platt–Trudgian `Λ ≤ 1/5` (normalização padrão) ⟺ `ATK.DBN.Lambda ≤ 1/20`. -/
theorem plattTrudgian_iff : ATK.ZeroClasses.PontesRH.PontePlattTrudgianLambda ↔ ATK.DBN.Lambda ≤ 1 / 20 := by
  unfold ATK.ZeroClasses.PontesRH.PontePlattTrudgianLambda
  rw [Lambda_escala]; constructor <;> intro h <;> linarith

/-- Composição: as três folhas de `ATK.DBN` (de Bruijn, Newman, monotonia) produzem a ponte padrão.
`IsClosed` entra provado (`ATK.DBNF.isClosed_S`). -/
theorem ponteDBN_de_folhas (hne : ATK.DBN.S.Nonempty) (hb : BddBelow ATK.DBN.S)
    (hup : ∀ s ∈ ATK.DBN.S, ∀ t, s ≤ t → t ∈ ATK.DBN.S) :
    ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman :=
  ponteDBN_iff.2 (ATK.DBN.rh_iff_Lambda_le_zero hne hb ATK.DBNF.isClosed_S hup)

end ATK.TransporteDBN

#print axioms ATK.TransporteDBN.Lambda_escala
#print axioms ATK.TransporteDBN.ponteDBN_iff
#print axioms ATK.TransporteDBN.rodgersTao_iff
#print axioms ATK.TransporteDBN.plattTrudgian_iff
#print axioms ATK.TransporteDBN.ponteDBN_de_folhas
#print axioms ATK.TransporteDBN.zerosReais_zero_iff
#print axioms ATK.TransporteDBN.H_differentiable
#print axioms ATK.TransporteDBN.isClosed_zerosReais
#print axioms ATK.TransporteDBN.bddBelow_iff
#print axioms ATK.TransporteDBN.nonempty_iff
#print axioms ATK.TransporteDBN.mono_iff
