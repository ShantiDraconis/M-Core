import ATK.WilsonVacuumObstruction

namespace ATK.A1EvenWilsonReplay
open ATK.A1ConcreteWilson ATK.WilsonSiteComplex ATK.SpecialUnitaryWilsonProducer
open MCore.YangMills.A1 MeasureTheory

noncomputable def concrete (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop) :
    RegulatedYM4Construction := construction n β (EvenReflection n β) transfer

/-- The reflection field is a genuine universal positivity assertion for even
periods, not the proposition True. -/
theorem reflection_field (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop) :
    (concrete n β transfer).reflectionPositive :=
  concrete_even_reflection n β

theorem fiber_measure_exact (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop)
    (a : Cutoff) (m : ℕ) [NeZero (2*m)] :
    ((concrete n β transfer).fiber a (evenVolume m)).measure =
       suWilson (N := Fin n) 4 (2*m) (β a (evenVolume m)) := rfl

theorem B1_B2_B3_even_fiber (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop)
    (a : Cutoff) (m : ℕ) [NeZero (2*m)] (τ : Fin 4) :
    MeasureInvariance (concrete n β transfer) ∧
    ObservableInvariance (concrete n β transfer) ∧
    Nonempty (ReflectionPositivityData (concrete n β transfer)) :=
  ⟨B1_exact n β _ _, B2_exact n β _ _, B3_original_nonempty n β transfer a m τ⟩

#print axioms reflection_field
#print axioms fiber_measure_exact
#print axioms B1_B2_B3_even_fiber
end ATK.A1EvenWilsonReplay
