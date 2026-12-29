import ATK.LigacaoNS
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# P-NS-001-R1, seção 5 — déficit espectral integral (integrais diretas)

Densidade espectral real auxiliar do dado gaussiano `u_ε = ε·curl(0,0,e^{-|x|²})`,
na convenção de Fourier `e^{-2πi x·ξ}` do kernel:

  `f_ε(ξ) = 4π⁵ε²(ξ₁²+ξ₂²)·e^{-2π²|ξ|²}`.

`f_ε` é uma função real em `E3`; não é a transformada complexa `v0S`. A identidade
`‖v0S S ξ‖² = f_ε ξ` para o campo de Schwartz concreto é uma obrigação separada.

Neste arquivo:

* `energyL`, `energyH`, `deficitMin`, `eta_frac`: definições integrais diretas, sem
  função gama incompleta e sem placeholders; as regiões `L` e `H` são parâmetros.
* `Hstar`: supremo sobre limiares estritamente positivos de `q·|{f_ε ≥ q}|`, com a
  medida convertida para real antes da multiplicação. Índice não vazio e conjunto de
  valores limitado superiormente (desigualdade de Markov) estão demonstrados.
* `deficitMin_ge`, `eta_frac_ge`, `Hstar_le_rational`: parte algébrica. As cotas
  integrais `hL`, `hH` e o lema de déficit `SpectralDeficit L H ε` entram como
  hipóteses explícitas: são obrigações abertas, não fechadas aqui.

Momentos (recalculados a partir de `f_ε`; integração esférica, média angular de
`ξ₁²+ξ₂²` igual a `2r²/3`):

  `Q_s = ∫|ξ|^{2s} f_ε = (16π⁶ε²/3)·(2π²)^{-(s+5/2)}·Γ(s+5/2)`,
  `A_ε = Q_0 = π^{3/2}ε²/√2`, `A_ε² = π³ε⁴/2`, `Q_1 = 5A_ε/(4π²)`.

Esses valores coincidem com as hipóteses `hA`, `hAE` de
`ATK.NSSpectralEnergyWindow.gaussian_formula_excludes_current_cover` em `ε = 27/10`.
`A² = π³/8` corresponde a `ε² = 1/2`, não ao dado `ε = 27/10` do kernel.

Nada aqui afirma regularidade de Navier–Stokes nem fecha P-NS-001-R1.
-/

open MeasureTheory Set Real
open ATK.LigacaoNS

namespace ATK.NSGaussianDeficit

/-! ### 1. Densidade e energia total -/

/-- Densidade espectral real `f_ε(ξ) = 4π⁵ε²(ξ₁²+ξ₂²)e^{-2π²|ξ|²}`. -/
noncomputable def f_eps (ε : ℝ) (ξ : E3) : ℝ :=
  4 * π ^ 5 * ε ^ 2 * ((ξ 0) ^ 2 + (ξ 1) ^ 2) * Real.exp (-(2 * π ^ 2) * ‖ξ‖ ^ 2)

theorem f_eps_nonneg (ε : ℝ) (ξ : E3) : 0 ≤ f_eps ε ξ := by
  unfold f_eps
  positivity

/-- Energia total `A_ε = ∫ f_ε`. -/
noncomputable def A_eps (ε : ℝ) : ℝ := ∫ ξ, f_eps ε ξ

theorem A_eps_nonneg (ε : ℝ) : 0 ≤ A_eps ε :=
  integral_nonneg fun ξ => f_eps_nonneg ε ξ

/-- Obrigação aberta: integrabilidade de `f_ε` (polinômio vezes gaussiana). -/
def IntegrableDensity (ε : ℝ) : Prop := Integrable (f_eps ε)

/-- Obrigação aberta: momento exato de ordem zero, na forma usada pelo kernel
(`A_ε² = π³ε⁴/2`). -/
def MomentA (ε : ℝ) : Prop := A_eps ε ^ 2 = π ^ 3 * ε ^ 4 / 2

/-! ### 5. Déficit espectral integral -/

/-- Energia na região `L`. -/
noncomputable def energyL (L : Set E3) (ε : ℝ) : ℝ := ∫ ξ in L, f_eps ε ξ

/-- Energia na região `H`. -/
noncomputable def energyH (H : Set E3) (ε : ℝ) : ℝ := ∫ ξ in H, f_eps ε ξ

/-- Déficit mínimo `min{∫_L f_ε, ½∫_H f_ε}`. -/
noncomputable def deficitMin (L H : Set E3) (ε : ℝ) : ℝ :=
  min (energyL L ε) (energyH H ε / 2)

/-- Fração de déficit `η(ε) = deficitMin / A_ε`. -/
noncomputable def eta_frac (L H : Set E3) (ε : ℝ) : ℝ :=
  deficitMin L H ε / A_eps ε

/-- Massa de nível `q·|{ξ : q ≤ f_ε ξ}|`, com a medida convertida para real. -/
noncomputable def levelMass (ε : ℝ) (q : {q : ℝ // 0 < q}) : ℝ :=
  q.val * (volume {ξ : E3 | q.val ≤ f_eps ε ξ}).toReal

/-- `Hstar ε = ⨆_{q > 0} q·|{f_ε ≥ q}|`. -/
noncomputable def Hstar (ε : ℝ) : ℝ := ⨆ q : {q : ℝ // 0 < q}, levelMass ε q

theorem levelIndex_nonempty : Nonempty {q : ℝ // 0 < q} := ⟨⟨1, one_pos⟩⟩

theorem levelMass_nonneg (ε : ℝ) (q : {q : ℝ // 0 < q}) : 0 ≤ levelMass ε q :=
  mul_nonneg q.2.le ENNReal.toReal_nonneg

/-- Desigualdade de Markov: cada massa de nível é limitada pela energia total. -/
theorem levelMass_le (ε : ℝ) (hint : IntegrableDensity ε) (q : {q : ℝ // 0 < q}) :
    levelMass ε q ≤ A_eps ε := by
  have h0 : 0 ≤ᵐ[volume] f_eps ε := ae_of_all _ fun ξ => f_eps_nonneg ε ξ
  have h := mul_meas_ge_le_integral_of_nonneg h0 hint q.val
  rw [measureReal_def] at h
  exact h

theorem Hstar_bddAbove (ε : ℝ) (hint : IntegrableDensity ε) :
    BddAbove (range (levelMass ε)) :=
  ⟨A_eps ε, by
    rintro _ ⟨q, rfl⟩
    exact levelMass_le ε hint q⟩

theorem Hstar_le_A (ε : ℝ) (hint : IntegrableDensity ε) : Hstar ε ≤ A_eps ε := by
  haveI := levelIndex_nonempty
  unfold Hstar
  exact ciSup_le (levelMass_le ε hint)

theorem Hstar_nonneg (ε : ℝ) (hint : IntegrableDensity ε) : 0 ≤ Hstar ε := by
  unfold Hstar
  exact (levelMass_nonneg ε ⟨1, one_pos⟩).trans (le_ciSup (Hstar_bddAbove ε hint) _)

/-- Obrigação aberta: lema de déficit espectral para as regiões `L`, `H`. -/
def SpectralDeficit (L H : Set E3) (ε : ℝ) : Prop :=
  Hstar ε ≤ A_eps ε - deficitMin L H ε

theorem deficitMin_ge (L H : Set E3) (ε : ℝ)
    (hL : A_eps ε / 100 ≤ energyL L ε)
    (hH : A_eps ε / 50 ≤ energyH H ε) :
    A_eps ε / 100 ≤ deficitMin L H ε := by
  unfold deficitMin
  apply le_min
  · exact hL
  · linarith

/-- Cota racional para `η`. -/
theorem eta_frac_ge (L H : Set E3) (ε : ℝ) (hA : 0 < A_eps ε)
    (hL : A_eps ε / 100 ≤ energyL L ε)
    (hH : A_eps ε / 50 ≤ energyH H ε) :
    (1 / 100 : ℝ) ≤ eta_frac L H ε := by
  unfold eta_frac
  rw [le_div_iff₀ hA]
  have hd := deficitMin_ge L H ε hL hH
  linarith

theorem Hstar_le_rational (L H : Set E3) (ε : ℝ)
    (hs : SpectralDeficit L H ε)
    (hL : A_eps ε / 100 ≤ energyL L ε)
    (hH : A_eps ε / 50 ≤ energyH H ε) :
    Hstar ε ≤ (99 / 100 : ℝ) * A_eps ε := by
  have hd := deficitMin_ge L H ε hL hH
  unfold SpectralDeficit at hs
  linarith

/-! ### Aritmética das margens -/

theorem pi_cubed_gt : (27 : ℝ) < π ^ 3 := by
  have h3 := Real.pi_gt_three
  have hq : (0 : ℝ) < π ^ 2 + 3 * π + 9 := by positivity
  nlinarith [mul_pos (sub_pos.mpr h3) hq]

/-- Margem na normalização `A² = π³/8` do texto (equivale a `ε² = 1/2`). -/
theorem margin_pi_cubed_div_eight :
    (27 / 8 : ℝ) < π ^ 3 / 8 ∧ (5373 / 80000 : ℝ) < 199 / 10000 * (π ^ 3 / 8) ∧
      (1 / 2560 : ℝ) < 5373 / 80000 := by
  have h := pi_cubed_gt
  refine ⟨by linarith, by linarith, by norm_num⟩

/-- Margem no dado do kernel `ε = 27/10`, a partir do momento exato. -/
theorem margin_of_moment (h : MomentA (27 / 10)) :
    (1 / 2560 : ℝ) < 199 / 10000 * A_eps (27 / 10) ^ 2 := by
  unfold MomentA at h
  rw [h]
  have hp := pi_cubed_gt
  nlinarith [hp]

#print axioms ATK.NSGaussianDeficit.f_eps_nonneg
#print axioms ATK.NSGaussianDeficit.A_eps_nonneg
#print axioms ATK.NSGaussianDeficit.levelIndex_nonempty
#print axioms ATK.NSGaussianDeficit.levelMass_nonneg
#print axioms ATK.NSGaussianDeficit.levelMass_le
#print axioms ATK.NSGaussianDeficit.Hstar_bddAbove
#print axioms ATK.NSGaussianDeficit.Hstar_le_A
#print axioms ATK.NSGaussianDeficit.Hstar_nonneg
#print axioms ATK.NSGaussianDeficit.deficitMin_ge
#print axioms ATK.NSGaussianDeficit.eta_frac_ge
#print axioms ATK.NSGaussianDeficit.Hstar_le_rational
#print axioms ATK.NSGaussianDeficit.pi_cubed_gt
#print axioms ATK.NSGaussianDeficit.margin_pi_cubed_div_eight
#print axioms ATK.NSGaussianDeficit.margin_of_moment

end ATK.NSGaussianDeficit
