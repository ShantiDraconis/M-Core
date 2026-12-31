import ATK.Termos
import ATK.ModeloPNP
import ATK.GramSchur
import ATK.AccumulatedTolerance
import ATK.BealSixSixTwoRecovered20261231
import ATK.NSAdaptiveRestartResidual20261230
import ATK.BSDRefinedFiniteResidual20261230

/-! Exact updated eleven native leaves. Every field corresponds to the
unchanged original producer, and the three new residuals are proven in
both directions. No field is inhabited by this structure by itself. -/
namespace ATK.Oraculo.LEGI
open ATK.Termos Filter Topology

theorem rh_exact : RH.produtor ↔ ATK.RiemannConcrete.CompressionUnbounded :=
  RH.exato.trans ATK.GramSchur.rh_iff_original_compressionUnbounded

theorem beal_exact : Beal.produtor ↔ ATK.BealFermatDescent.ExclusaoResidualDescidaFullSpectrumSixSixTwo :=
  ATK.BealFermatDescent.descent_iff_full_spectrum_six_six_two

theorem ns_exact : NS.produtorO3 ATK.LigacaoNS.modeloNS ↔ ATK.NSSpectralEnergyWindow.MinimalAdaptiveRestartResidual :=
  (ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real _).symm.trans ATK.NSSpectralEnergyWindow.O3_iff_minimal_adaptive_restart_residual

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

def SATLengthRecordDivergence : Prop :=
  ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic,
    Tendsto (MCore.Accumulated.lengthRecord A) atTop atTop

theorem pnp_exact : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ↔ SATLengthRecordDivergence := by
  change ¬ ATK.LigacaoPNP.EmP ATK.ModeloPNP.SAT ↔ SATLengthRecordDivergence
  rw [ATK.LigacaoPNP.emPClassical_iff, MCore.Accumulated.native_not_EmP_iff_length_spikes]
  constructor
  · intro h A
    exact (MCore.Accumulated.lengthRecord_tendsto_iff_spikes A).mpr (h _ satCharacteristic_spec A)
  · intro h χ hχ A
    have he := satCharacteristic_unique χ hχ
    subst χ
    exact (MCore.Accumulated.lengthRecord_tendsto_iff_spikes A).mp (h A)

theorem bsdO7_exact :
    BSD.produtorO7 ATK.BSDRefinada.modeloCompleto ↔
    ATK.BSDRefinedFiniteResidual.ExactFiniteResidualCoefficientGlobal :=
  ATK.BSDRefinedFiniteResidual.refinedOpen_iff_finite_residual

structure OriginalTerminalTerms (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : Prop where
  rh : RH.produtor
  beal : Beal.produtor
  nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

structure FolhasLEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : Prop where
  rh : ATK.RiemannConcrete.CompressionUnbounded
  beal : ATK.BealFermatDescent.ExclusaoResidualDescidaFullSpectrumSixSixTwo
  nsO3 : ATK.NSSpectralEnergyWindow.MinimalAdaptiveRestartResidual
  pnp : SATLengthRecordDivergence
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : ATK.BSDRefinedFiniteResidual.ExactFiniteResidualCoefficientGlobal
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- All eleven original exact producers are recovered field by field. -/
theorem original_terminal_terms_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (f : FolhasLEGI H Y) : OriginalTerminalTerms H Y :=
  ⟨rh_exact.mpr f.rh,beal_exact.mpr f.beal,ns_exact.mpr f.nsO3,pnp_exact.mpr f.pnp,
  f.bsdB6,f.bsdO6,bsdO7_exact.mpr f.bsdO7,f.hodgeB5,f.hodgeO5,f.ymB7,f.ymO8⟩

theorem LEGI_of_original_terminal_terms {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (f : OriginalTerminalTerms H Y) : FolhasLEGI H Y :=
  ⟨rh_exact.mp f.rh,beal_exact.mp f.beal,ns_exact.mp f.nsO3,pnp_exact.mp f.pnp,
  f.bsdB6,f.bsdO6,bsdO7_exact.mp f.bsdO7,f.hodgeB5,f.hodgeO5,f.ymB7,f.ymO8⟩

theorem eleven_LEGI_iff_original (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    FolhasLEGI H Y ↔ OriginalTerminalTerms H Y :=
  ⟨original_terminal_terms_of_LEGI,LEGI_of_original_terminal_terms⟩

#print axioms rh_exact
#print axioms beal_exact
#print axioms ns_exact
#print axioms pnp_exact
#print axioms bsdO7_exact
#print axioms original_terminal_terms_of_LEGI
#print axioms LEGI_of_original_terminal_terms
#print axioms eleven_LEGI_iff_original
end ATK.Oraculo.LEGI
