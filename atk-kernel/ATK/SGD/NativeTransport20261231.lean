import ATK.SGD.Core
import ATK.Oraculo.LEGIUnconditionalInputs20261231

/-! SGD integrates only the proven transports. The terminal inputs and
metadata remain explicit; the structure itself cannot manufacture them. -/
namespace SGD.Native
open ATK.Oraculo.LEGI ATK.Termos

def bealTransport : Transport ATK.BealCoprimeExponentPrecision.ExclusaoResidualDescidaPrecisionMinimal Beal.produtor :=
  ⟨beal_exact.mpr, beal_exact.mp⟩

def originalLeavesTransport
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    Transport (FolhasLEGI H Y) (ATK.Oraculo.FolhasAbertas H Y) :=
  ⟨(original_folhas_iff_LEGI H Y).mpr,(original_folhas_iff_LEGI H Y).mp⟩

def lacunasTransport
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    Transport (FolhasLEGI H Y) (ATK.ClosedMathReal.Lacunas H Y) :=
  ⟨(lacunas_iff_LEGI H Y).mpr,(lacunas_iff_LEGI H Y).mp⟩

def exactFinalRootTransport
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (c f pr e : Prop) :
    Transport (c ∧ f ∧ pr ∧ e ∧ OpenMathLEGI H Y ∧ KnownBridgesLEGI H Y)
      (Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e))) :=
  ⟨(finalRootReal_iff_open_and_bridges H Y c f pr e).mpr,
    (finalRootReal_iff_open_and_bridges H Y c f pr e).mp⟩

theorem beal_original_producer
    (h : ATK.BealCoprimeExponentPrecision.ExclusaoResidualDescidaPrecisionMinimal) :
    Beal.produtor := bealTransport.forward h

/-- The SGD composition primitive consumes the existing verified native
input facts, without supplying the remaining open mathematical propositions. -/
theorem nativeInputs : UnconditionalInputs := unconditionalInputs

theorem closedMath_of_actual_leaves
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (L : FolhasLEGI H Y) : ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real ((lacunasTransport H Y).forward L)

#print axioms SGD.Transport.compose
#print axioms SGD.eliminate
#print axioms SGD.partition
#print axioms SGD.map_preserves_metadata
#print axioms bealTransport
#print axioms originalLeavesTransport
#print axioms lacunasTransport
#print axioms exactFinalRootTransport
#print axioms beal_original_producer
#print axioms nativeInputs
#print axioms closedMath_of_actual_leaves
end SGD.Native
