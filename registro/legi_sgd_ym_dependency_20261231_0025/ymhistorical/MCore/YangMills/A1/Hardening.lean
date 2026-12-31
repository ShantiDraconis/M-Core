import MCore.YangMills.A1.RegulatedConstruction

namespace MCore.YangMills.A1

open MeasureTheory

structure MeasureInvariance (C : RegulatedYM4Construction) : Prop where
  measurableGauge :
    ∀ a L g, @Measurable (C.fiber a L).State (C.fiber a L).State
      (C.fiber a L).measurable (C.fiber a L).measurable (C.GaugeAction a L g)
  map_eq :
    ∀ a L g,
      @Measure.map (C.fiber a L).State (C.fiber a L).State
        (C.fiber a L).measurable (C.fiber a L).measurable
        (C.GaugeAction a L g) (C.fiber a L).measure =
        (C.fiber a L).measure

structure ObservableInvariance (C : RegulatedYM4Construction) : Prop where
  invariant :
    ∀ a L (O : C.Signature.Observable) (g : C.Signature.GaugeGroup)
      (x : (C.fiber a L).State),
      C.observable a L O (C.GaugeAction a L g x) =
        C.observable a L O x

structure ReflectionPositivityData (C : RegulatedYM4Construction) where
  Test : Type
  reflect : Test → Test
  pairing : Test → Test → ℂ
  hermitianReflection : ∀ f, pairing (reflect f) f = star (pairing f (reflect f))
  nonnegative : ∀ f, 0 ≤ (pairing (reflect f) f).re

structure PositiveTransferData (C : RegulatedYM4Construction) where
  State : Type
  [instNormedAddCommGroup : NormedAddCommGroup State]
  [instInnerProductSpace : InnerProductSpace ℂ State]
  transfer : State →L[ℂ] State
  positive : ∀ x, 0 ≤ (inner ℂ x (transfer x) : ℂ).re
  symmetric : ∀ x y, (inner ℂ (transfer x) y : ℂ) = inner ℂ x (transfer y)
  contraction : ∀ x, ‖transfer x‖ ≤ ‖x‖

attribute [instance] PositiveTransferData.instNormedAddCommGroup
attribute [instance] PositiveTransferData.instInnerProductSpace

structure A1ScientificWitness (C : RegulatedYM4Construction) where
  measureInvariance : MeasureInvariance C
  observableInvariance : ObservableInvariance C
  reflectionPositivity : ReflectionPositivityData C
  positiveTransfer : PositiveTransferData C
  uniformity : UniformRegulatorControl C

def A1ScientificOpenBridge (C : RegulatedYM4Construction) : Prop :=
  Nonempty (A1ScientificWitness C)

theorem a1_witness_supplies_uniformity {C : RegulatedYM4Construction}
    (W : A1ScientificWitness C) : A1UniformityBridge C :=
  ⟨W.uniformity⟩

end MCore.YangMills.A1
