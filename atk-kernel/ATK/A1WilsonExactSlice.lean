import ATK.SpecialUnitaryWilsonProducer

/- Exact declarations from MCore.YangMills.A1.RegulatedConstruction and Hardening. Source slices retain types verbatim; full imported K24 tree not reproduced. -/
namespace MCore.YangMills.A1
open MeasureTheory
structure ModelSignature where
  Dimension : Type
  GaugeGroup : Type
  Regulator : Type
  Volume : Type
  Coupling : Type
  Action : Type
  Observable : Type

structure RegulatedMeasureFiber where
  State : Type
  measurable : MeasurableSpace State
  measure : @MeasureTheory.Measure State measurable

structure RegulatedYM4Construction where
  Signature : ModelSignature
  fiber : Signature.Regulator → Signature.Volume → RegulatedMeasureFiber
  admissible : Signature.Regulator → Signature.Volume → Prop
  GaugeAction :
    ∀ a L, Signature.GaugeGroup → (fiber a L).State → (fiber a L).State
  ObservableValue : Type
  observable :
    ∀ a L, Signature.Observable → (fiber a L).State → ObservableValue
  gaugeInvariantMeasure : Prop
  gaugeInvariantObservables : Prop
  reflectionPositive : Prop
  positiveTransferOperator : Prop


/-- Typed gauge invariance of every regulated measure. This replaces the
opaque proposition at the certification boundary. -/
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

/-- Typed gauge invariance of every regulated observable. -/
structure ObservableInvariance (C : RegulatedYM4Construction) : Prop where
  invariant :
    ∀ a L (O : C.Signature.Observable) (g : C.Signature.GaugeGroup)
      (x : (C.fiber a L).State),
      C.observable a L O (C.GaugeAction a L g x) =
        C.observable a L O x


end MCore.YangMills.A1
