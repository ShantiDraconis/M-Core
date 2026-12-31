
import MCore.YangMills.A1.YangMillsHabitant

namespace MCore.YangMills.A1

/-- The original #1383 inhabitant already contains exactly the adapter of
the original #715 target. The model, regulator, physical Hilbert space,
Hamiltonian, gap scale and transfer obligations are not changed. -/
theorem habitant_implies_B60_target
    (h : YANG_MILLS_HABITANT_OPEN_MATH) : YM_B60_UNCONDITIONAL_TARGET := by
  rcases h with ⟨Y⟩
  exact ⟨Y.start.regulated,Y.start.frontier,Y.physicalData,Y.hamiltonian,
    Y.gapScale,Y.obligations,⟨Y.physicalRealization⟩⟩

/-- Replay both original consumers from their same stronger independent
producer; this does not construct that producer. -/
theorem habitant_replay_both_consumers
    (h : YANG_MILLS_HABITANT_OPEN_MATH) :
    YM_F2_F4_F7_OPEN_MATH ∧ B6_REAL_OPEN_MATH :=
  ⟨yang_mills_habitant_closes_open_math h,
    b60_unconditional_target_closes_open_math (habitant_implies_B60_target h)⟩

/-- The exact extra vacuum input needed to recover the stronger
historical inhabitant from B60, in the same physical realization. -/
def B60WithSameVacuum : Prop :=
  ∃ (C : RegulatedYM4Construction)
    (F : K20ScientificFrontier)
    (D : K14PhysicalHilbertData)
    (H : K14HamiltonianOperator D)
    (G : K14GapScale D)
    (O : K30SpectralTransferObligations F D H G),
      Nonempty (B60ConcretePhysicalAdapter C F D H G O) ∧
      Nonempty (K14VacuumAxiom D H)

theorem habitant_iff_B60WithSameVacuum :
    YANG_MILLS_HABITANT_OPEN_MATH ↔ B60WithSameVacuum := by
  constructor
  · rintro ⟨Y⟩
    exact ⟨Y.start.regulated,Y.start.frontier,Y.physicalData,Y.hamiltonian,
      Y.gapScale,Y.obligations,⟨Y.physicalRealization⟩,⟨Y.vacuumAxiom⟩⟩
  · rintro ⟨C,F,D,H,G,O,⟨A⟩,⟨V⟩⟩
    obtain ⟨δ,hδ⟩ := b60_adapter_closes_conditional_chain A
    exact ⟨{
      start := ⟨C,F⟩
      physicalData := D
      hamiltonian := H
      gapScale := G
      obligations := O
      physicalRealization := A
      vacuumAxiom := V
      delta := δ
      massGap := hδ }⟩

#print axioms habitant_implies_B60_target
#print axioms habitant_replay_both_consumers
#print axioms habitant_iff_B60WithSameVacuum
end MCore.YangMills.A1

