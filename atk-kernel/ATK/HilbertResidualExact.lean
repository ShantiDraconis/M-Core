import ATK.ResidualFourierExact
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set
open scoped BigOperators
namespace MCore.RH.NB
structure NBHilbertData where
  H : Type
  instNormedAddCommGroup : NormedAddCommGroup H
  instInnerProductSpace : InnerProductSpace ℝ H
  instCompleteSpace : CompleteSpace H
  chi : H

attribute [instance] NBHilbertData.instNormedAddCommGroup
attribute [instance] NBHilbertData.instInnerProductSpace
attribute [instance] NBHilbertData.instCompleteSpace

namespace NBHilbertData

variable (D : NBHilbertData)

/-- A generator family is data, not a density or convergence assumption. -/
def GeneratorFamily := ℕ → D.H
noncomputable def coefficientApproximantAt
    (rho : D.GeneratorFamily) (N : ℕ) (c : Fin N → ℝ) : D.H :=
  ∑ i, c i • rho i
end NBHilbertData
end MCore.RH.NB

namespace MCore.RH.R0
open MCore.RH.NB

def zeroInfinityDomain : Set BaseDomain := Set.Ioi 0
noncomputable def ambientMeasure : Measure BaseDomain := volume
noncomputable def zeroInfinityMeasure : Measure BaseDomain :=
  ambientMeasure.restrict zeroInfinityDomain
noncomputable def twoExponent : ENNReal := 2

noncomputable def residualRepresentativeR {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  chiRepresentative x - ∑ i : Fin N, c i * rhoRepresentative i x

theorem residualC_eq_real {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    residualRepresentativeC c x = (residualRepresentativeR c x : ℂ) := by
  unfold residualRepresentativeC residualRepresentativeR complexFiniteCombinationRepresentative
  simp [chiRepresentativeC, rhoRepresentativeC]

theorem chiR_measurable : Measurable chiRepresentative := by
  unfold chiRepresentative
  exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const

theorem rhoR_measurable (i : ℕ) : Measurable (rhoRepresentative i) := by
  unfold rhoRepresentative rhoBase
  exact (measurable_const.div (measurable_const.mul measurable_id)).fract

theorem residualR_measurable {N : ℕ} (c : Fin N → ℝ) : Measurable (residualRepresentativeR c) := by
  unfold residualRepresentativeR
  exact chiR_measurable.sub (Finset.measurable_sum _ fun i _ => measurable_const.mul (rhoR_measurable i))

theorem residualR_memLp {N : ℕ} (c : Fin N → ℝ) :
    MemLp (residualRepresentativeR c) 2 zeroInfinityMeasure := by
  have hi := (memLp_two_iff_integrable_sq_norm (logResidualC_measurable c).aestronglyMeasurable).mp
    (logResidualC_memLp_two c)
  rw [← lado_eq_logResidualC] at hi
  simp_rw [ATK.MellinPlancherel.norm_sq_lado, residualC_eq_real, Complex.norm_real] at hi
  have hs := (ATK.MellinPlancherel.integrableOn_Ioi_iff
     (fun t => ‖residualRepresentativeR c t‖ ^ 2)).mpr hi
  apply (memLp_two_iff_integrable_sq_norm (residualR_measurable c).aestronglyMeasurable).mpr
  exact hs

theorem chi_memLp_two : MemLp chiRepresentative 2 zeroInfinityMeasure := by
  have h := residualR_memLp (Fin.elim0 : Fin 0 → ℝ)
  have he : residualRepresentativeR (Fin.elim0 : Fin 0 → ℝ) = chiRepresentative := by
    funext x
    unfold residualRepresentativeR
    simp
  rw [he] at h
  exact h

theorem rho_memLp_two (n : ℕ) : MemLp (rhoRepresentative n) 2 zeroInfinityMeasure := by
  classical
  let k : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
  let c : Fin (n+1) → ℝ := fun i => if i = k then 1 else 0
  have hr := residualR_memLp c
  have hc := chi_memLp_two
  have he : (fun x => chiRepresentative x - residualRepresentativeR c x) = rhoRepresentative n := by
    funext x
    unfold residualRepresentativeR
    rw [sub_sub_cancel]
    have hsum : ∑ i : Fin (n+1), c i * rhoRepresentative i x = rhoRepresentative k x := by
      classical
      rw [Finset.sum_eq_single k]
      · simp [c]
      · intro i hi hik
        simp [c, hik]
      · simp
    exact hsum
  rw [← he]
  exact hc.sub hr

noncomputable def chiLpConcrete : Lp ℝ twoExponent zeroInfinityMeasure :=
  chi_memLp_two.toLp chiRepresentative

noncomputable def rhoLp (n : ℕ) : Lp ℝ twoExponent zeroInfinityMeasure :=
  (rho_memLp_two n).toLp (rhoRepresentative n)

noncomputable abbrev ConcreteH := Lp ℝ (2 : ENNReal) zeroInfinityMeasure

noncomputable def concreteNBData : MCore.RH.NB.NBHilbertData where
  H := ConcreteH
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  chi := by simpa [ConcreteH, twoExponent] using chiLpConcrete

noncomputable def concreteGeneratorFamily : concreteNBData.GeneratorFamily :=
  fun n => by simpa [concreteNBData, ConcreteH, twoExponent] using rhoLp n

noncomputable def concreteFiniteCombination {N : ℕ} (c : Fin N → ℝ) : concreteNBData.H :=
  ∑ i : Fin N, c i • concreteGeneratorFamily i

theorem concreteChi_coeFn_ae :
    ((show ConcreteH from concreteNBData.chi) : ℝ → ℝ) =ᵐ[zeroInfinityMeasure] chiRepresentative := by
  simpa [concreteNBData, ConcreteH, twoExponent, chiLpConcrete] using chi_memLp_two.coeFn_toLp

theorem concreteGeneratorFamily_coeFn_ae (n : ℕ) :
    ((show ConcreteH from concreteGeneratorFamily n) : ℝ → ℝ) =ᵐ[zeroInfinityMeasure]
      rhoRepresentative n := by
  simpa [concreteGeneratorFamily, concreteNBData, ConcreteH, twoExponent, rhoLp] using
    (rho_memLp_two n).coeFn_toLp

theorem concreteFiniteCombination_coeFn_ae {N : ℕ} (c : Fin N → ℝ) :
    ((show ConcreteH from concreteFiniteCombination c) : ℝ → ℝ) =ᵐ[zeroInfinityMeasure]
      (fun x : ℝ => ∑ i : Fin N, c i * rhoRepresentative i x) := by
  classical
  change ((∑ i : Fin N, c i • (show ConcreteH from concreteGeneratorFamily i) : ConcreteH) : ℝ → ℝ)
      =ᵐ[zeroInfinityMeasure] (fun x : ℝ => ∑ i : Fin N, c i * rhoRepresentative i x)
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ?_
  have hterm (i : Fin N) :
      (((c i • (show ConcreteH from concreteGeneratorFamily i)) : ConcreteH) : ℝ → ℝ)
        =ᵐ[zeroInfinityMeasure] (fun x => c i * rhoRepresentative i x) := by
    filter_upwards [Lp.coeFn_smul (c i) (show ConcreteH from concreteGeneratorFamily i),
      concreteGeneratorFamily_coeFn_ae i] with x hsmul hgen
    simp [hsmul, hgen, Pi.smul_apply, smul_eq_mul]
  have hall : ∀ᵐ x ∂zeroInfinityMeasure, ∀ i : Fin N,
      (((c i • (show ConcreteH from concreteGeneratorFamily i)) : ConcreteH) : ℝ → ℝ) x =
        c i * rhoRepresentative i x := ae_all_iff.mpr hterm
  filter_upwards [hall] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem residualCarrier_coeFn_ae {N : ℕ} (c : Fin N → ℝ) :
    ((show ConcreteH from concreteNBData.chi - concreteFiniteCombination c) : ℝ → ℝ)
      =ᵐ[zeroInfinityMeasure] residualRepresentativeR c := by
  filter_upwards [Lp.coeFn_sub (show ConcreteH from concreteNBData.chi)
    (show ConcreteH from concreteFiniteCombination c),
    concreteChi_coeFn_ae, concreteFiniteCombination_coeFn_ae c] with x hsub hchi hcomb
  change (((show ConcreteH from concreteNBData.chi) - (show ConcreteH from concreteFiniteCombination c) : ConcreteH) : ℝ → ℝ) x = _
  rw [hsub]
  simp [hchi,hcomb,residualRepresentativeR]

theorem residualCarrier_norm_sq_eq_integral {N : ℕ} (c : Fin N → ℝ) :
    ‖concreteNBData.chi - concreteFiniteCombination c‖ ^ 2 =
      ∫ x : ℝ in Ioi 0, ‖residualRepresentativeC c x‖ ^ 2 := by
  change ‖(show ConcreteH from concreteNBData.chi - concreteFiniteCombination c)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  change _ = ∫ x : ℝ, ‖residualRepresentativeC c x‖ ^ 2 ∂zeroInfinityMeasure
  apply integral_congr_ae
  filter_upwards [residualCarrier_coeFn_ae c] with x hx
  rw [hx, real_inner_self_eq_norm_sq, residualC_eq_real, Complex.norm_real]

noncomputable def concreteCombinationC {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x
noncomputable def concreteResidualC {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  chiRepresentativeC x - concreteCombinationC c x
noncomputable def criticalLine (t : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)
def MellinPlancherelResidual : Prop :=
  ∀ {N : ℕ} (c : Fin N → ℝ),
    ‖concreteNBData.chi - concreteFiniteCombination c‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, Complex.normSq (mellin (concreteResidualC c) (criticalLine t))

theorem mellinPlancherelResidual_proved : MellinPlancherelResidual := by
  intro N c
  rw [residualCarrier_norm_sq_eq_integral, residual_mellin_energy]
  simp only [one_div, Complex.normSq_eq_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have h : concreteResidualC c = residualRepresentativeC c := rfl
  rw [h]
  congr 3
  norm_num [criticalLine, Complex.ofReal_div]
  ring

noncomputable def criticalLinePoint (t : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)
noncomputable def concreteResidual {N : ℕ} (c : Fin N → ℝ) : concreteNBData.H :=
  concreteNBData.chi -
    concreteNBData.coefficientApproximantAt concreteGeneratorFamily N c
def CriticalLineMellinPlancherel : Prop :=
  ∀ {N : ℕ} (c : Fin N → ℝ),
    ‖concreteResidual c‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        Complex.normSq (mellin (residualRepresentativeC c) (criticalLinePoint t))

theorem criticalLineMellinPlancherel_proved : CriticalLineMellinPlancherel := by
  intro N c
  exact mellinPlancherelResidual_proved c

#print axioms residualR_memLp
#print axioms chi_memLp_two
#print axioms rho_memLp_two
#print axioms residualCarrier_norm_sq_eq_integral
#print axioms mellinPlancherelResidual_proved
#print axioms criticalLineMellinPlancherel_proved
end MCore.RH.R0
