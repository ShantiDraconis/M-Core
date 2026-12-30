import ATK.DarmonMerelSeis
import ATK.BealReduction
namespace ATK.BealDarmonMerelJointFrontier
open ATK.Conditional.Beal ATK.BealDarmonMerel ATK.BealReduction ATK.DarmonMerelReducao

theorem cube_of_beal (h : BealConjectureQ) : DarmonMerelCube := by
  intro n A B C hn hA hB hAB he
  have hC : 0 < C := by
    by_contra hnot
    have hz : C = 0 := by omega
    subst C
    have hpos : 0 < A ^ n + B ^ n := by positivity
    rw [he] at hpos
    norm_num at hpos
  exact (beal_iff_primitive.mp h) A B C n n 3 hA hB hC (by omega) (by omega) (by decide) hAB he

theorem square_frontier_no_six :
    DarmonMerelSq ↔ DMSq 9 ∧ ∀ p, p.Prime → 5 ≤ p → DMSq p := by
  constructor
  · intro h
    exact ⟨fun A B C hA hB hAB => h 9 A B C (by decide) hA hB hAB,
      fun p _ hp A B C hA hB hAB => h p A B C (by omega) hA hB hAB⟩
  · intro h
    exact ATK.DarmonMerelReducao.darmonMerelSq_iff.mpr ⟨ATK.DarmonMerelSeis.dmSq_seis, h⟩

theorem beal_and_b8_iff_square_frontier :
    BealConjectureQ ∧ DarmonMerel ↔
      BealConjectureQ ∧ (DMSq 9 ∧ ∀ p, p.Prime → 5 ≤ p → DMSq p) := by
  constructor
  · rintro ⟨hb,hs,hc⟩
    exact ⟨hb,square_frontier_no_six.mp hs⟩
  · rintro ⟨hb,hs⟩
    exact ⟨hb,square_frontier_no_six.mpr hs,cube_of_beal hb⟩
#print axioms cube_of_beal
#print axioms square_frontier_no_six
#print axioms beal_and_b8_iff_square_frontier
end ATK.BealDarmonMerelJointFrontier
