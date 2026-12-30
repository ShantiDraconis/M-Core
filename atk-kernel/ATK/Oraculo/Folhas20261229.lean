import ATK.GramSchur
import ATK.FinalRootSpec
import ATK.TerminalReductionDelta
import ATK.TerminalWitnesses
import ATK.NSSpectralEnergyWindow
import ATK.NSClosedAngularProducer
import ATK.NSMinimalAngularResidual
import ATK.AccumulatedTolerance
import ATK.BealQ4SecondSplit
import ATK.BealQ4OddCubic
import ATK.BealQ4PrimeFive
import ATK.BealQ4EvenLifts
import ATK.BealQ4SevenSupport
import ATK.BSDRefinedFiniteForced

/-!
# Folhas abertas do FINAL_ROOT real, segundo o oráculo (29/12/2026)

Saída `.lean` de `atk-kernel/mcnf/oraculo_arvore.py`. Dos 14 campos de `ATK.ClosedMathReal.Lacunas H Y`,
o caminho já fornece 3: `nsB3` (`ATK.NSCriterio.criterio`), `mordellWeil` (`ATK.MordellWeilGeral.mordellWeil`)
e `modularidade`, que se reduz a `bsdO7` (`ATK.BSDContinuationBound.modularidade_of_refined`). Restam 11 folhas.
`alvo_de_folhas` é a cadeia exata que o kernel aceita: as 11 folhas implicam o alvo real.
Nada aqui prova uma folha; o arquivo só fixa o que falta.
-/

namespace ATK.Oraculo

open ATK.Termos

/-- Exact residual of the original RH field. Both directions are established
by the already certified terminal compression theorem, including finite exact
vanishing; no asymptotic zero is substituted for a finite witness. -/
theorem rh_iff_native_compression :
    RH.produtor ↔ ATK.RiemannConcrete.CompressionUnbounded :=
  RH.exato.trans (ATK.TerminalWitnesses.rh_iff_compression_extended_sup.trans
    ATK.RiemannConcrete.compression_unbounded_iff_extended_sup.symm)

/-- Every genuine primitive solution satisfies the certified prime and cubic
nonresidue restrictions. This narrows the Beal search domain without
assuming Beal or losing a counterexample. -/
theorem beal_iff_exact_nonresidue :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactNonresidue :=
  ATK.BealFermatDescent.residual_descida_iff_q4_filtered.trans
    ATK.BealFermatDescent.residual_q4_iff_exactNonresidue

/-- Stronger prime-support filter: every genuine candidate of the cubic
even-fourth branch forces 3 to be a fourth power at primes dividing either
cubic base. This uses the newly certified arithmetic result, not an
additional assumption on primitive solutions. -/
theorem beal_iff_exact_fourth_nonresidue :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactFourthNonresidue :=
  ATK.BealFermatDescent.residual_descida_iff_q4_filtered.trans
    ATK.BealFermatDescent.residual_q4_iff_exactFourthNonresidue

theorem beal_iff_exact_factor :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactFactor :=
  beal_iff_exact_fourth_nonresidue.trans
    ATK.BealFermatDescent.residual_fourth_nonresidue_iff_factor

theorem beal_iff_exact_eighth :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactEighth :=
  beal_iff_exact_factor.trans ATK.BealFermatDescent.residual_factor_iff_eighth



/-- A second exact coprime split forces 41 into the normalized fourth
base and imposes an integer lower bound, without losing a genuine solution. -/
theorem beal_iff_exact_second :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactSecond :=
  beal_iff_exact_eighth.trans ATK.BealFermatDescent.residual_eighth_iff_second

/-- Third oriented coprime split: the two branches force 410 or 95489
into the fourth-power base, together with the strengthened exact lower bound. -/
theorem beal_iff_exact_third :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactThird :=
  beal_iff_exact_second.trans ATK.BealFermatDescent.residual_second_iff_third

#print axioms beal_iff_exact_third

/-- Both third splits force the prime product 17*41*137, eliminating
the previous disjunctive divisibility restriction in the actual leaf. -/
theorem beal_iff_exact_both_third :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactBothThird :=
  beal_iff_exact_third.trans ATK.BealFermatDescent.residual_third_iff_both_third

#print axioms beal_iff_exact_both_third

theorem beal_iff_exact_odd_cubic :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactOddCubic :=
  beal_iff_exact_both_third.trans ATK.BealFermatDescent.residual_both_third_iff_odd_cubic

#print axioms beal_iff_exact_odd_cubic

theorem beal_iff_exact_prime_five :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactPrimeFive :=
  beal_iff_exact_odd_cubic.trans ATK.BealFermatDescent.residual_odd_cubic_iff_prime_five

#print axioms beal_iff_exact_prime_five

theorem beal_iff_exact_even_lift :
    Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactEvenLift :=
  beal_iff_exact_prime_five.trans ATK.BealFermatDescent.residual_prime_five_iff_even_lift

#print axioms beal_iff_exact_even_lift

/-- Original Navier–Stokes O3, restricted to survival beyond explicit safe
time for data outside the zero, scale-small and Picard-reaching classes. -/
theorem ns_iff_high_data_reach :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSEnergySafeEntry.HighDataReach :=
  ATK.NSEnergySafeEntry.O3_iff_high_data_reach

/-- The genuine O3 residual may be discharged by any attained energy
window, without a requirement to survive up to the fixed safe-time horizon. -/
theorem ns_iff_high_data_energy_window :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSEnergySafeEntry.HighDataEnergyWindow :=
  ATK.NSEnergySafeEntry.O3_iff_high_data_energy_window

/-- The proved initial spectral-band producer removes every datum to
which it applies from the residual high-data obligation. -/
theorem ns_iff_no_spectral_band :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataNoSpectralBand :=
  ATK.NSSpectralEnergyWindow.O3_iff_no_spectral_band

/-- The canonical integral supersedes all previous band and margin choices. -/
theorem ns_iff_no_integrated_floor :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataNoIntegratedFloor :=
  ATK.NSSpectralEnergyWindow.O3_iff_no_integrated_floor

/-- The verified angular critical class is now discharged by the genuine
Fourier energy estimates and the original window producer. -/
theorem ns_iff_beyond_angular_critical :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataBeyondAngularCritical :=
  ATK.NSSpectralEnergyWindow.O3_iff_beyond_angular_critical

/-- Attained critical entry, with the earlier safe time and energy-product
conditions discharged by the original producer. -/
theorem ns_iff_attained_angular_entry :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataAttainsAngularEntry :=
  ATK.NSSpectralEnergyWindow.O3_iff_attained_angular_entry

/-- The equality face is discharged by strict radial variance on the genuine
Fourier slice. Only strictly supercritical initial data remain, and the
returned slice may lie on the closed critical cap. -/
theorem ns_iff_above_angular_cap :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataAboveAngularCap :=
  ATK.NSSpectralEnergyWindow.O3_iff_above_angular_cap

#print axioms ns_iff_above_angular_cap

theorem ns_iff_no_angular_picard :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.HighDataNoAngularPicard :=
  ATK.NSSpectralEnergyWindow.O3_iff_no_angular_picard

#print axioms ns_iff_no_angular_picard

theorem ns_iff_minimal_angular_residual :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.MinimalAngularResidual :=
  ATK.NSSpectralEnergyWindow.O3_iff_minimal_angular_residual

#print axioms ns_iff_minimal_angular_residual

/-- The exact infinite budget of the actual SAT deciders; finite experiments
do not inhabit this proposition. -/
def SATBudgetDivergence : Prop :=
  ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
    (∀ w, w ∈ ATK.ModeloPNP.SAT ↔ χ w = true) →
    ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Filter.Tendsto
        (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A)))
        Filter.atTop Filter.atTop

theorem pnp_iff_native_budget :
    PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ↔ SATBudgetDivergence :=
  MCore.Accumulated.native_not_EmP_iff_divergent_compression ATK.ModeloPNP.SAT


/-- The characteristic function is fixed by the actual SAT language.
It is not a polynomial-time witness. -/
noncomputable def SATCharacteristic (w : ATK.LigacaoPNP.Palavra) : Bool := by
  classical
  exact if w ∈ ATK.ModeloPNP.SAT then true else false

theorem satCharacteristic_spec (w : ATK.LigacaoPNP.Palavra) :
    w ∈ ATK.ModeloPNP.SAT ↔ SATCharacteristic w=true := by
  classical
  unfold SATCharacteristic
  by_cases h : w ∈ ATK.ModeloPNP.SAT <;> simp [h]

theorem satCharacteristic_unique (χ : ATK.LigacaoPNP.Palavra → Bool)
    (hχ : ∀ w,w ∈ ATK.ModeloPNP.SAT ↔ χ w=true) :
    χ=SATCharacteristic := by
  classical
  funext w
  by_cases h : w∈ATK.ModeloPNP.SAT
  · exact ((hχ w).mp h).trans ((satCharacteristic_spec w).mp h).symm
  · have hn : χ w≠true := fun ht => h ((hχ w).mpr ht)
    have hsn : SATCharacteristic w≠true := fun ht => h ((satCharacteristic_spec w).mpr ht)
    cases h₁ : χ w <;> cases h₂ : SATCharacteristic w <;> simp_all

/-- One natural monotone record on the actual SAT deciders replaces
an arbitrary word enumeration and accumulated real budget in the leaf. -/
def SATLengthRecordDivergence : Prop :=
  ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic,
    Filter.Tendsto (MCore.Accumulated.lengthRecord A) Filter.atTop Filter.atTop

theorem pnp_iff_native_length_record :
    PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ↔ SATLengthRecordDivergence := by
  change ¬ ATK.LigacaoPNP.EmP ATK.ModeloPNP.SAT ↔ SATLengthRecordDivergence
  rw [MCore.Accumulated.native_not_EmP_iff_length_spikes]
  constructor
  · intro h A
    exact (MCore.Accumulated.lengthRecord_tendsto_iff_spikes A).mpr (h _ satCharacteristic_spec A)
  · intro h χ hχ A
    have he := satCharacteristic_unique χ hχ
    subst χ
    exact (MCore.Accumulated.lengthRecord_tendsto_iff_spikes A).mp (h A)

/-- Both old and new residuals have the same original type; the
length record is an exact replacement, never a weaker finite test. -/
theorem sat_budget_iff_length_record : SATBudgetDivergence ↔ SATLengthRecordDivergence :=
  pnp_iff_native_budget.symm.trans pnp_iff_native_length_record

theorem sat_length_record_actual_witness (h : SATLengthRecordDivergence)
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (K N : ℕ) :
    ∃ w : ATK.LigacaoPNP.Palavra, N≤w.length ∧
      (w.length+2)^K<1+MCore.Frontier.runtime A w :=
  MCore.Accumulated.length_spikes_attained A
    ((MCore.Accumulated.lengthRecord_tendsto_iff_spikes A).mp (h A)) K N

#print axioms sat_budget_iff_length_record
#print axioms sat_length_record_actual_witness

#print axioms SATCharacteristic
#print axioms satCharacteristic_spec
#print axioms satCharacteristic_unique
#print axioms SATLengthRecordDivergence
#print axioms pnp_iff_native_length_record

/-- Sha finiteness is not another independent producer of the refined
identity: the actual leading coefficient is nonzero and Nat.card of an
infinite Sha would vanish. -/
theorem bsd_refined_iff_exact_coefficient :
    BSD.produtorO7 ATK.BSDRefinada.modeloCompleto ↔
      ATK.BSDRefinedFiniteForced.ExactLeadingCoefficientGlobal :=
  ATK.BSDRefinedFiniteForced.refinedOpen_iff_exact_global

/-- The actual coefficient is real by analytic conjugation. The exact real
cross-product retains the positive torsion square and all arithmetic factors. -/
theorem bsd_refined_iff_real_crossProduct :
    BSD.produtorO7 ATK.BSDRefinada.modeloCompleto ↔
      ATK.BSDRefinedFiniteForced.ExactRealCrossProductGlobal :=
  ATK.BSDRefinedFiniteForced.refinedOpen_iff_real_crossProduct_global

#print axioms bsd_refined_iff_real_crossProduct

/-- As 11 folhas abertas, na ordem dos campos de `Lacunas`. -/
structure FolhasAbertas (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : ATK.RiemannConcrete.CompressionUnbounded
  beal : ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactEvenLift
  nsO3 : ATK.NSSpectralEnergyWindow.MinimalAngularResidual
  pnp : SATLengthRecordDivergence
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : ATK.BSDRefinedFiniteForced.ExactRealCrossProductGlobal
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- Exact chain: the 11 residual leaves provide the 12 current fields and the two already certified accessors. -/
theorem lacunas_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (f : FolhasAbertas H Y) :
    ATK.ClosedMathReal.Lacunas H Y where
  rh := rh_iff_native_compression.mpr f.rh
  beal := beal_iff_exact_even_lift.mpr f.beal
  nsO3 := ns_iff_minimal_angular_residual.mpr f.nsO3
  pnp := pnp_iff_native_length_record.mpr f.pnp
  modularidade := ATK.BSDContinuationBound.modularidade_of_refined (bsd_refined_iff_real_crossProduct.mpr f.bsdO7)
  bsdB6 := f.bsdB6
  bsdO6 := f.bsdO6
  bsdO7 := bsd_refined_iff_real_crossProduct.mpr f.bsdO7
  hodgeB5 := f.hodgeB5
  hodgeO5 := f.hodgeO5
  ymB7 := f.ymB7
  ymO8 := f.ymO8

/-- As 11 folhas implicam o alvo real (`closedMath_real`). -/
theorem alvo_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (f : FolhasAbertas H Y) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real (lacunas_de_folhas f)

/-- E as 14 lacunas devolvem as 11 folhas: a redução não perde nem acrescenta nada. -/
theorem folhas_de_lacunas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (l : ATK.ClosedMathReal.Lacunas H Y) :
    FolhasAbertas H Y :=
  ⟨rh_iff_native_compression.mp l.rh, beal_iff_exact_even_lift.mp l.beal,
    ns_iff_minimal_angular_residual.mp l.nsO3, pnp_iff_native_length_record.mp l.pnp,
    l.bsdB6, l.bsdO6, bsd_refined_iff_real_crossProduct.mp l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩

/-- **Testemunha final**: o `FINAL_ROOT` real é habitado exatamente quando os quatro metadados e as
11 folhas valem. -/
theorem final_root_iff_folhas (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ FolhasAbertas H Y := by
  rw [ATK.FinalRootSpec.final_root_real_nonempty_iff]
  exact ⟨fun ⟨a, b, c', d, l⟩ => ⟨a, b, c', d, folhas_de_lacunas l⟩,
    fun ⟨a, b, c', d, l⟩ => ⟨a, b, c', d, lacunas_de_folhas l⟩⟩

#print axioms lacunas_de_folhas
#print axioms alvo_de_folhas
#print axioms folhas_de_lacunas
#print axioms final_root_iff_folhas
end ATK.Oraculo

#print axioms ATK.Oraculo.lacunas_de_folhas
#print axioms ATK.Oraculo.alvo_de_folhas
#print axioms ATK.Oraculo.folhas_de_lacunas
#print axioms ATK.Oraculo.final_root_iff_folhas

#print axioms ATK.Oraculo.rh_iff_native_compression
#print axioms ATK.Oraculo.beal_iff_exact_nonresidue
#print axioms ATK.Oraculo.ns_iff_high_data_reach
#print axioms ATK.Oraculo.pnp_iff_native_budget

#print axioms ATK.Oraculo.beal_iff_exact_fourth_nonresidue

#print axioms ATK.Oraculo.bsd_refined_iff_exact_coefficient

#print axioms ATK.Oraculo.beal_iff_exact_factor

#print axioms ATK.Oraculo.beal_iff_exact_eighth

#print axioms ATK.Oraculo.beal_iff_exact_eighth
#print axioms ATK.Oraculo.beal_iff_exact_second

#print axioms ATK.Oraculo.ns_iff_high_data_energy_window

#print axioms ATK.Oraculo.ns_iff_no_spectral_band

#print axioms ATK.Oraculo.ns_iff_no_integrated_floor
#print axioms ATK.Oraculo.ns_iff_beyond_angular_critical

#print axioms ATK.Oraculo.ns_iff_attained_angular_entry

namespace ATK.Oraculo
open ATK.Termos Filter Topology

/-- Direct original RH consumer, using a bounded, positive,
orientation-preserving coordinate of the actual finite defects. -/
theorem rh_iff_native_dual_balance :
    RH.produtor ↔ Tendsto
      (fun N => ATK.LURNI.realBalance (ATK.Conditional.Riemann.DN N) 1) atTop (𝓝 0) :=
  RH.exato.trans ATK.GramSchur.rh_iff_unit_dual_balance

theorem ns_iff_oriented_angular_residual :
    NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.OrientedAngularResidual :=
  ns_iff_minimal_angular_residual.trans ATK.NSSpectralEnergyWindow.oriented_angular_iff_minimal.symm

theorem bsd_refined_iff_oriented_coefficient :
    BSD.produtorO7 ATK.BSDRefinada.modeloCompleto ↔
      ATK.BSDRefinedFiniteForced.ExactOrientedCoefficientGlobal :=
  bsd_refined_iff_real_crossProduct.trans ATK.BSDRefinedFiniteForced.oriented_coefficient_iff_real_crossProduct.symm

/-- The pole of positive divergence for the genuine natural SAT record;
the other pole must not be mistaken for a polynomial-time lower bound. -/
def SATNorthPole : Prop :=
  ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic,
    Tendsto (fun n => ATK.LURNI.realDominance (MCore.Accumulated.lengthRecord A n : ℝ) 1)
      atTop (𝓝 1)

theorem satNorthPole_iff_lengthRecord : SATNorthPole ↔ SATLengthRecordDivergence := by
  constructor
  · intro h A
    have hdiv := (ATK.LURNI.real_dominance_unit_divergence_iff
      (fun n => (MCore.Accumulated.lengthRecord A n : ℝ))
      (fun _ => Nat.cast_nonneg _)).mp (h A)
    apply tendsto_atTop.mpr
    intro b
    have he := tendsto_atTop.mp hdiv (b:ℝ)
    filter_upwards [he] with n hn
    exact_mod_cast hn
  · intro h A
    apply (ATK.LURNI.real_dominance_unit_divergence_iff
      (fun n => (MCore.Accumulated.lengthRecord A n : ℝ))
      (fun _ => Nat.cast_nonneg _)).mpr
    exact tendsto_natCast_atTop_atTop.comp (h A)

theorem pnp_iff_north_pole :
    PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ↔ SATNorthPole :=
  pnp_iff_native_length_record.trans satNorthPole_iff_lengthRecord.symm

#print axioms rh_iff_native_dual_balance
#print axioms ns_iff_oriented_angular_residual
#print axioms bsd_refined_iff_oriented_coefficient
#print axioms satNorthPole_iff_lengthRecord
#print axioms pnp_iff_north_pole
end ATK.Oraculo

/-! The seven original witness fields can be consumed independently from
the latest eleven leaves. These terms discharge transport, not the leaves.
No proof of another family or extra converse is needed in the forward route. -/
namespace ATK.Oraculo
open ATK.Termos

theorem witness_rh_of_leaf (h : ATK.RiemannConcrete.CompressionUnbounded) :
    IsEmpty ATK.ForaDaLinha.ZeroFora :=
  RH.produtor_iff_empty.mp (rh_iff_native_compression.mpr h)

theorem witness_beal_of_leaf (h : ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactEvenLift) :
    ∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z :=
  ATK.Obstrucoes.beal_iff_sem_obstrucao.mp (Beal.fecha (beal_iff_exact_even_lift.mpr h))

theorem witness_ns_of_leaf (h : ATK.NSSpectralEnergyWindow.MinimalAngularResidual) :
    ¬ ATK.CadeiaCompleta.ObstrucaoNS :=
  ATK.CadeiaCompleta.ns_iff_sem_obstrucao.mp
    (NS.fecha_oficial ATK.NSCriterio.criterio (ns_iff_minimal_angular_residual.mpr h))

theorem witness_pnp_of_leaf (h : SATLengthRecordDivergence) :
    ¬ ATK.CadeiaCompleta.ObstrucaoPNP :=
  ATK.CadeiaCompleta.pnp_iff_sem_obstrucao.mp
    (ATK.ClosedMathReal.lacuna_pnp_iff.mp (pnp_iff_native_length_record.mpr h))

theorem witness_bsd_of_leaves
    (b6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (o6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (o7 : ATK.BSDRefinedFiniteForced.ExactRealCrossProductGlobal) :
    ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto :=
  (ATK.Obstrucoes.bsd_iff_sem_obstrucao ATK.BSDRefinada.modeloCompleto).mp
    (BSD.fecha b6 o6 (bsd_refined_iff_real_crossProduct.mpr o7))

theorem witness_hodge_of_leaves {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    (b5 : Hodge.ponteB5 H) (o5 : Hodge.produtorO5 H) :
    ¬ ATK.Obstrucoes.ObstrucaoHodge H :=
  (ATK.Obstrucoes.hodge_iff_sem_obstrucao H).mp (Hodge.fecha b5 o5)

theorem witness_ym_of_leaves {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (b7 : YM.ponteB7 Y) (o8 : YM.produtorO8 Y) :
    ¬ ATK.Obstrucoes.ObstrucaoYM Y :=
  (ATK.Obstrucoes.ym_iff_sem_obstrucao Y).mp (YM.fecha b7 o8)

theorem witnesses_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (f : FolhasAbertas H Y) :
    ATK.TerminalWitnesses.Witnesses H Y :=
  ⟨witness_rh_of_leaf f.rh, witness_beal_of_leaf f.beal, witness_ns_of_leaf f.nsO3,
   witness_pnp_of_leaf f.pnp, witness_bsd_of_leaves f.bsdB6 f.bsdO6 f.bsdO7,
   witness_hodge_of_leaves f.hodgeB5 f.hodgeO5, witness_ym_of_leaves f.ymB7 f.ymO8⟩

theorem exactBounds_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (f : FolhasAbertas H Y) :
    ATK.TerminalWitnesses.ExactTerminalBounds H Y :=
  (ATK.TerminalWitnesses.witnesses_iff_exactBounds H Y).mp (witnesses_de_folhas f)

/-- The direct forward path accepts the exact current leaves; it does not add
the converse NS/OS, nor the already derived modularity, as premises. -/
theorem terminal_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (w : FolhasAbertas H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  (final_root_iff_folhas H Y c f pr e).mpr ⟨hc, hf, hp, he, w⟩

#print axioms witness_rh_of_leaf
#print axioms witness_beal_of_leaf
#print axioms witness_ns_of_leaf
#print axioms witness_pnp_of_leaf
#print axioms witness_bsd_of_leaves
#print axioms witness_hodge_of_leaves
#print axioms witness_ym_of_leaves
#print axioms witnesses_de_folhas
#print axioms exactBounds_de_folhas
#print axioms terminal_de_folhas
end ATK.Oraculo

namespace ATK.Oraculo
open ATK.Termos ATK.BealFermatDescent

/-- All three finite-field restrictions are consequences of a genuine
primitive equality, never additional independent assumptions. -/
def Q4ThreePrimeLiftRestriction (a b x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      ((3∣u ∨ 2∣v) → 7∣a) ∧ ((2∣v ∧ 2∣w) → 5∣a) ∧ ((3∣v ∧ 6∣w) → 19∣a)) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      ((3∣u ∨ 2∣v) → 7∣b) ∧ ((2∣v ∧ 2∣w) → 5∣b) ∧ ((3∣v ∧ 6∣w) → 19∣b))

theorem q4_three_prime_lifts_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4ThreePrimeLiftRestriction a b x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    have hnew : a^(4*u)+b^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz]; exact heq
    exact ⟨fun h => (q4_original_seven_support ha hb hab heq u v w hu).1 ⟨hx,hy,hz,h2,h⟩,
      fun h => q4_five_divides_of_even_vw ha hb hu h2 hab hnew h.1 h.2,
      fun h => q4_nineteen_divides_of_three_six_lifts ha hb hu h2 hab hnew h.1 h.2⟩
  · rintro ⟨hy,hx,hz,h2⟩
    have hnew : b^(4*u)+a^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz,add_comm]; exact heq
    exact ⟨fun h => (q4_original_seven_support ha hb hab heq u v w hu).2 ⟨hy,hx,hz,h2,h⟩,
      fun h => q4_five_divides_of_even_vw hb ha hu h2 hab.symm hnew h.1 h.2,
      fun h => q4_nineteen_divides_of_three_six_lifts hb ha hu h2 hab.symm hnew h.1 h.2⟩

#print axioms q4_three_prime_lifts_of_solution

def BealThreePrimeLiftResidual : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → Q4ThreePrimeLiftRestriction a b x y z →
    a^x+b^y ≠ c^z

theorem beal_even_lift_iff_three_prime_lift :
    ExclusaoResidualDescidaQ4ExactEvenLift ↔ BealThreePrimeLiftResidual := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf h6 _
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf h6
  · intro h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf h6 hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4g h442 h424 h244 hab hp h4 he ht ho hf h6
      (q4_three_prime_lifts_of_solution ha hb hab hEq) hEq

theorem beal_iff_exact_three_prime_lift : Beal.produtor ↔ BealThreePrimeLiftResidual :=
  beal_iff_exact_even_lift.trans beal_even_lift_iff_three_prime_lift

theorem witness_beal_of_three_prime_lift (h : BealThreePrimeLiftResidual) :
    ∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z :=
  witness_beal_of_leaf (beal_even_lift_iff_three_prime_lift.mpr h)

#print axioms Q4ThreePrimeLiftRestriction
#print axioms BealThreePrimeLiftResidual
#print axioms beal_even_lift_iff_three_prime_lift
#print axioms beal_iff_exact_three_prime_lift
#print axioms witness_beal_of_three_prime_lift
end ATK.Oraculo

namespace ATK.Oraculo
open ATK.Termos
/-- Substitute the strengthened equation-generated Beal residual in the
original eleven-field constructor. The ten other producers are unchanged. -/
theorem folhas_de_three_prime_lift {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (rh : ATK.RiemannConcrete.CompressionUnbounded)
    (beal : BealThreePrimeLiftResidual)
    (ns : ATK.NSSpectralEnergyWindow.MinimalAngularResidual)
    (pnp : SATLengthRecordDivergence)
    (b6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (o6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (o7 : ATK.BSDRefinedFiniteForced.ExactRealCrossProductGlobal)
    (b5 : Hodge.ponteB5 H) (o5 : Hodge.produtorO5 H)
    (b7 : YM.ponteB7 Y) (o8 : YM.produtorO8 Y) :
    FolhasAbertas H Y :=
  ⟨rh, beal_even_lift_iff_three_prime_lift.mpr beal, ns, pnp, b6, o6, o7,
    b5, o5, b7, o8⟩

#print axioms folhas_de_three_prime_lift
end ATK.Oraculo

namespace ATK.Oraculo
open ATK.Termos Filter Topology
/-- The old conditional residual is a consequence of the modern leaf,
without requiring either older bridge premise for this direction. -/
theorem residual_962_of_three_prime_lift (h : BealThreePrimeLiftResidual) :
    ATK.BealCompleto.ExclusaoResidualFinal :=
  ATK.BealCompleto.residual_de_beal (Beal.fecha (beal_iff_exact_three_prime_lift.mpr h))

#print axioms residual_962_of_three_prime_lift
end ATK.Oraculo
