import ATK.Oraculo.FolhasLEGIBridge20261230
import ATK.BSDHistoricalContinuation518

namespace ATK.Oraculo.LEGI
open ATK.Termos
open ATK.ClosedMath ATK.ClosedMathReal ATK.FinalRoot ATK.FinalRootSpec

/-- Use the actual models already connected to NS, Cook–Levin and BSD.
The Hodge and Yang–Mills model arguments remain explicit. -/
noncomputable def nativeModels (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : Models where
  ns := ATK.LigacaoNS.modeloNS
  cx := ATK.ModeloPNP.modeloPNP
  sat := ATK.ModeloPNP.SAT
  hodge := H
  bsd := ATK.BSDRefinada.modeloCompleto
  ym := Y

/-- The old CLOSED_MATH real fields and the 11 current LEGI fields are
logically equivalent. This is transport, not a proof of those fields. -/
theorem lacunas_iff_LEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    Lacunas H Y ↔ FolhasLEGI H Y :=
  ⟨fun L => (original_folhas_iff_LEGI H Y).mp (ATK.Oraculo.folhas_de_lacunas L),
    fun L => ATK.Oraculo.lacunas_de_folhas ((original_folhas_iff_LEGI H Y).mpr L)⟩

theorem closedMathReal_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (L : FolhasLEGI H Y) :
    ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real ((lacunas_iff_LEGI H Y).mpr L)

/-- Direct consumer of all eight legacy terminal producers in the original
FINAL_ROOT, retaining the genuine models. -/
theorem produtores_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (L : FolhasLEGI H Y) :
    Produtores (nativeModels H Y) := by
  let w := original_terminal_terms_of_LEGI L
  exact ⟨RH.produtor_iff_empty.mp w.rh, ATK.BealCompleto.residual_de_beal (Beal.fecha w.beal),
    w.nsO3,w.pnp,w.hodgeO5,w.bsdO6,w.bsdO7,w.ymO8⟩

/-- The old OPEN_MATH requires the stronger specific RH log-rate.
Do not silently replace it by the weaker convergence statement. -/
theorem openMath_of_LEGI_and_logRate {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (L : FolhasLEGI H Y)
    (hLog : ATK.Conditional.Riemann.UniformLogBound) :
    OpenObligations (nativeModels H Y) := by
  let w := original_terminal_terms_of_LEGI L
  have hG := ATK.Conditional.Beal.beal_iff_gcdLowerBound.mp (Beal.fecha w.beal)
  have hSmall : ATK.Conditional.Beal.GCDLowerBoundSmallExponents := by
    intro a b c x y z ha hb hc hx hy hz _ he
    exact hG a b c x y z ha hb hc hx hy hz he
  exact ⟨hLog,hSmall,w.nsO3,w.pnp,w.hodgeO5,w.bsdO6,w.bsdO7,w.ymO8⟩

/-- The legacy block of seven propositions needs no extra FLT or Darmon–Merel
hypothesis when the stronger native LEGI Beal field itself has a proof. -/
theorem closedMath_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (L : FolhasLEGI H Y) :
    SevenStatements (nativeModels H Y) := by
  let w := original_terminal_terms_of_LEGI L
  exact ⟨RH.fecha w.rh,Beal.fecha w.beal,
    NS.fecha ATK.NSCriterio.criterio w.nsO3,PNP.fecha ATK.CookLevinNP.cookLevin w.pnp,
    Hodge.fecha w.hodgeB5 w.hodgeO5,BSD.fecha w.bsdB6 w.bsdO6 w.bsdO7,
    YM.fecha w.ymB7 w.ymO8⟩

theorem finalRootClay_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e) (L : FolhasLEGI H Y) :
    Nonempty (FINAL_ROOT (SClay (nativeModels H Y) c f pr e)) :=
  (final_root_nonempty_iff (nativeModels H Y) c f pr e).mpr
    ⟨hc,hf,hp,he,produtores_of_LEGI L⟩

theorem finalRootReal_of_LEGI {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e) (L : FolhasLEGI H Y) :
    Nonempty (FINAL_ROOT (SReal H Y c f pr e)) :=
  (final_root_iff_LEGI H Y c f pr e).mpr ⟨hc,hf,hp,he,L⟩

/-- The eight actual open native producers. Independent of the three known
mathematical bridges, which still require faithful Lean terms. -/
structure OpenMathLEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : Prop where
  rh : ATK.RiemannConcrete.CompressionUnbounded
  beal : ATK.BealCoprimeExponentPrecision.ExclusaoResidualDescidaPrecisionMinimal
  ns : ATK.NSSpectralEnergyWindow.MinimalAdaptiveRestartResidual
  pnp : SATLengthRecordDivergence
  bsdRank : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : ATK.BSDRefinedFiniteResidual.ExactFiniteResidualCoefficientGlobal
  hodge : Hodge.produtorO5 H
  ym : YM.produtorO8 Y

structure KnownBridgesLEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : Prop where
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : Hodge.ponteB5 H
  ymB7 : YM.ponteB7 Y

theorem folhas_iff_open_and_bridges (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    FolhasLEGI H Y ↔ OpenMathLEGI H Y ∧ KnownBridgesLEGI H Y := by
  constructor
  · intro L
    exact ⟨⟨L.rh,L.beal,L.nsO3,L.pnp,L.bsdO6,L.bsdO7,L.hodgeO5,L.ymO8⟩,
      ⟨L.bsdB6,L.hodgeB5,L.ymB7⟩⟩
  · rintro ⟨O,B⟩
    exact ⟨O.rh,O.beal,O.ns,O.pnp,B.bsdB6,O.bsdRank,O.bsdRefined,B.hodgeB5,O.hodge,B.ymB7,O.ym⟩

theorem beal_original_of_LEGI
    (h : ATK.BealCoprimeExponentPrecision.ExclusaoResidualDescidaPrecisionMinimal) :
    ATK.Conditional.Beal.BealConjecture := Beal.fecha (beal_exact.mpr h)

theorem beal_openMath_of_LEGI
    (h : ATK.BealCoprimeExponentPrecision.ExclusaoResidualDescidaPrecisionMinimal) :
    ATK.Conditional.Beal.GCDLowerBoundSmallExponents := by
  have hG := ATK.Conditional.Beal.beal_iff_gcdLowerBound.mp (beal_original_of_LEGI h)
  intro a b c x y z ha hb hc hx hy hz _ he
  exact hG a b c x y z ha hb hc hx hy hz he

theorem legacy_producers_of_openMathLEGI
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (O : OpenMathLEGI H Y) :
    Produtores (nativeModels H Y) :=
  ⟨RH.produtor_iff_empty.mp (rh_exact.mpr O.rh),
    ATK.BealCompleto.residual_de_beal (beal_original_of_LEGI O.beal),
    ns_exact.mpr O.ns,pnp_exact.mpr O.pnp,O.hodge,O.bsdRank,bsdO7_exact.mpr O.bsdRefined,O.ym⟩

theorem closedMathReal_of_open_and_bridges
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (O : OpenMathLEGI H Y) (B : KnownBridgesLEGI H Y) :
    ClosedMathRealAlvo H Y :=
  closedMathReal_of_LEGI ((folhas_iff_open_and_bridges H Y).mpr ⟨O,B⟩)

theorem finalRootReal_iff_open_and_bridges
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (c f pr e : Prop) :
    Nonempty (FINAL_ROOT (SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ OpenMathLEGI H Y ∧ KnownBridgesLEGI H Y := by
  rw [final_root_iff_LEGI,folhas_iff_open_and_bridges]

/-- Original historical continuation consumers no longer need a separate
continuation premise when the exact native O7 field is inhabited. -/
theorem historical_1146_of_LEGI
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (O : OpenMathLEGI H Y) :
    ATK.BSDBridge.BSDRank ↔ ATK.BSDBridge.RankEquality :=
  ATK.BSDHistoricalContinuation518.original_1146_replay (bsdO7_exact.mpr O.bsdRefined)

theorem historical_2112_of_LEGI
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (O : OpenMathLEGI H Y) (hLow : ClayBSDProof.RankDecomposition.LowRankTheorem) :
    ClayBSD.Conjecture ↔ ClayBSDProof.RankDecomposition.RankOpen :=
  ATK.BSDHistoricalContinuation518.original_2112_replay (bsdO7_exact.mpr O.bsdRefined) hLow

#print axioms historical_1146_of_LEGI
#print axioms historical_2112_of_LEGI
#print axioms folhas_iff_open_and_bridges
#print axioms beal_original_of_LEGI
#print axioms beal_openMath_of_LEGI
#print axioms legacy_producers_of_openMathLEGI
#print axioms closedMathReal_of_open_and_bridges
#print axioms finalRootReal_iff_open_and_bridges

#print axioms lacunas_iff_LEGI
#print axioms closedMathReal_of_LEGI
#print axioms produtores_of_LEGI
#print axioms openMath_of_LEGI_and_logRate
#print axioms closedMath_of_LEGI
#print axioms finalRootClay_of_LEGI
#print axioms finalRootReal_of_LEGI

end ATK.Oraculo.LEGI
