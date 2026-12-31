import ATK.A1EvenWilsonReplay
import ATK.WilsonTransferComplexForm

/- Exact PositiveTransferData structure from historical Hardening (explicit
   scalar argument inner ℂ for Lean 4.35 elaboration). No replacement by an
   unrelated Hilbert space or arbitrary zero operator. -/
namespace MCore.YangMills.A1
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


end MCore.YangMills.A1

namespace ATK.A1WilsonTransferReplay
open ATK.A1ConcreteWilson ATK.A1EvenWilsonReplay ATK.WilsonSiteComplex
open ATK.WilsonTransferPositive ATK.SpecialUnitaryWilsonProducer
open MCore.YangMills.A1 MeasureTheory
open scoped ENNReal

noncomputable local instance a1TransferMS (n : ℕ) : MeasurableSpace (SU (Fin n)) := borel _

noncomputable abbrev SliceState (n : ℕ) (L : Volume) :=
  Lp ℂ 2 (μ (d := 3) (L := (L : ℕ)) (N := Fin n))

/-- All finite positive periods and all nonnegative couplings. -/
def FiniteTransfer (n : ℕ) (β : Cutoff → Volume → ℝ) : Prop :=
  ∀ a L, (∀ f : SliceState n L, 0 ≤ (inner ℂ f (CTcontract (β a L) f)).re) ∧
    (∀ f g : SliceState n L, inner ℂ (CTcontract (β a L) f) g =
      inner ℂ f (CTcontract (β a L) g)) ∧
    (∀ f : SliceState n L, ‖CTcontract (β a L) f‖ ≤ ‖f‖)

theorem finiteTransfer (n : ℕ) (β : Cutoff → Volume → ℝ) (hb : ∀ a L, 0 ≤ β a L) :
    FiniteTransfer n β := by
  intro a L
  exact ⟨CTcontract_positive (hb a L), CTcontract_symmetric (β a L),
    CTcontract_contractive (β a L)⟩

noncomputable def constructionWithTransfer (n : ℕ) (β : Cutoff → Volume → ℝ) :
    RegulatedYM4Construction :=
  concrete n β (FiniteTransfer n β)

theorem transfer_field (n : ℕ) (β : Cutoff → Volume → ℝ) (hb : ∀ a L, 0 ≤ β a L) :
    (constructionWithTransfer n β).positiveTransferOperator :=
  finiteTransfer n β hb

noncomputable def B4_data (n : ℕ) (β : Cutoff → Volume → ℝ) (a : Cutoff)
    (L : Volume) (hb : 0 ≤ β a L) :
    PositiveTransferData (constructionWithTransfer n β) where
  State := SliceState n L
  transfer := CTcontract (β a L)
  positive := CTcontract_positive hb
  symmetric := CTcontract_symmetric (β a L)
  contraction := CTcontract_contractive (β a L)

theorem B4_original_nonempty (n : ℕ) (β : Cutoff → Volume → ℝ) (a : Cutoff)
    (L : Volume) (hb : 0 ≤ β a L) :
    Nonempty (PositiveTransferData (constructionWithTransfer n β)) :=
  ⟨B4_data n β a L hb⟩

theorem B1_B2_B3_B4_even_fiber (n : ℕ) (β : Cutoff → Volume → ℝ)
    (a : Cutoff) (m : ℕ) [NeZero (2*m)] (τ : Fin 4)
    (hb : 0 ≤ β a (evenVolume m)) :
    MeasureInvariance (constructionWithTransfer n β) ∧
    ObservableInvariance (constructionWithTransfer n β) ∧
    Nonempty (ReflectionPositivityData (constructionWithTransfer n β)) ∧
    Nonempty (PositiveTransferData (constructionWithTransfer n β)) := by
  obtain ⟨h1,h2,h3⟩ := B1_B2_B3_even_fiber n β (FiniteTransfer n β) a m τ
  exact ⟨h1,h2,h3,B4_original_nonempty n β a (evenVolume m) hb⟩

#print axioms finiteTransfer
#print axioms transfer_field
#print axioms B4_data
#print axioms B4_original_nonempty
#print axioms B1_B2_B3_B4_even_fiber
end ATK.A1WilsonTransferReplay
