import MCore.OpenMath.BealQ10FinalMixedLeaf
import MCore.K10

namespace MCore.OpenMath.BealQ10

open MCore.OpenMath.BealProbe

private theorem observedDefect_pos (d : MCore.BealData) :
    0 < observedDefect d := by
  unfold observedDefect
  exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ d.a_pos)

private theorem observedDefect_commonDivisor
    (d : MCore.BealData)
    (hgt : 1 < observedDefect d) :
    MCore.CommonDivisor (observedDefect d) d.a d.b d.c := by
  refine ⟨hgt, ?_, ?_, ?_⟩
  · exact MCore.nat_dvd_trans
      (Nat.gcd_dvd_left (Nat.gcd d.a d.b) d.c)
      (Nat.gcd_dvd_left d.a d.b)
  · exact MCore.nat_dvd_trans
      (Nat.gcd_dvd_left (Nat.gcd d.a d.b) d.c)
      (Nat.gcd_dvd_right d.a d.b)
  · exact Nat.gcd_dvd_right (Nat.gcd d.a d.b) d.c

theorem materialPrimitiveExclusion_closes_beal
    (h : MaterialPrimitiveExclusion) :
    MCore.BealConjecture := by
  intro d
  by_cases hcp : MCore.CommonPrime d.a d.b d.c
  · exact hcp
  · have hNoCommon :
        ¬ ∃ q : Nat, MCore.CommonDivisor q d.a d.b d.c := by
      intro hex
      exact hcp ((MCore.commonPrime_iff_commonDivisor).2 hex)
    have hle : observedDefect d ≤ 1 := by
      by_cases he : observedDefect d ≤ 1
      · exact he
      · have hgt : 1 < observedDefect d := Nat.lt_of_not_ge he
        exact False.elim (hNoCommon ⟨observedDefect d, observedDefect_commonDivisor d hgt⟩)
    have hone : 1 ≤ observedDefect d :=
      Nat.succ_le_of_lt (observedDefect_pos d)
    have heq : observedDefect d = 1 := Nat.le_antisymm hle hone
    exact False.elim (h d heq)

/-- Full corrected root: no diagonal or mixed exclusions are silently assumed. -/
def FinalRoot : Prop := DiagonalFamilyMinCut ∧ FinalMixedExclusion

theorem finalRoot_closes_beal
    (h : FinalRoot) :
    MCore.BealConjecture := by
  exact materialPrimitiveExclusion_closes_beal
    (finalMixedExclusion_closes_Q10 h.1 h.2)

theorem beal_to_finalRoot (h : MCore.BealConjecture) : FinalRoot :=
  ⟨diagonalFamilyMinCut_of_beal h, fiveMixedFamilyMinCut_of_beal h⟩

theorem finalRoot_iff_beal : FinalRoot ↔ MCore.BealConjecture :=
  ⟨finalRoot_closes_beal, beal_to_finalRoot⟩

/-- Faithful public mathematical interface. An independently verified external
    theorem can supply this exact claim by giving a divisor >1 of all bases.
    No external proof is imported or asserted by this declaration. -/
def ExternalBealCommonDivisor : Prop :=
  ∀ a b c x y z : Nat, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z →
    ∃ p : Nat, 1 < p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

theorem externalBealCommonDivisor_iff_beal :
    ExternalBealCommonDivisor ↔ MCore.BealConjecture := by
  constructor
  · intro h d
    exact (MCore.commonPrime_iff_commonDivisor).2
      (h d.a d.b d.c d.x d.y d.z d.a_pos d.b_pos d.c_pos
        d.x_gt_two d.y_gt_two d.z_gt_two d.equation)
  · intro h a b c x y z ha hb hc hx hy hz heq
    let d : MCore.BealData := {
      a := a
      b := b
      c := c
      x := x
      y := y
      z := z
      a_pos := ha
      b_pos := hb
      c_pos := hc
      x_gt_two := hx
      y_gt_two := hy
      z_gt_two := hz
      equation := heq
    }
    rcases h d with ⟨p, hp, hpa, hpb, hpc⟩
    exact ⟨p, hp.1, hpa, hpb, hpc⟩

/-- This is a transport proof, not an inhabitant of the external claim. -/
theorem externalBealCommonDivisor_to_finalRoot (h : ExternalBealCommonDivisor) :
    FinalRoot :=
  beal_to_finalRoot (externalBealCommonDivisor_iff_beal.mp h)

#print axioms MCore.OpenMath.BealQ10.beal_to_finalRoot
#print axioms MCore.OpenMath.BealQ10.finalRoot_iff_beal
#print axioms MCore.OpenMath.BealQ10.externalBealCommonDivisor_iff_beal
#print axioms MCore.OpenMath.BealQ10.externalBealCommonDivisor_to_finalRoot

/-- External/global publication root: identical to the frozen terminal root. -/
def GlobalExternalRoot : Prop := FinalRoot

theorem globalExternalRoot_closes_beal
    (h : GlobalExternalRoot) :
    MCore.BealConjecture :=
  finalRoot_closes_beal h

#print axioms MCore.OpenMath.BealQ10.materialPrimitiveExclusion_closes_beal
#print axioms MCore.OpenMath.BealQ10.finalRoot_closes_beal
#print axioms MCore.OpenMath.BealQ10.globalExternalRoot_closes_beal

end MCore.OpenMath.BealQ10
