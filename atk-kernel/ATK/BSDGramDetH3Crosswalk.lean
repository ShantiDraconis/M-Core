import ATK.BSDGramPositiveDefinite
import ATK.RecoveredH3.H3_Regulator

open ATK.LigacaoBSD ATK.BSDInvariantes ATK.BSDRegulatorPositive ATK.BSDGramPositiveDefinite
open MCore.Heights

namespace ATK.BSDGramDetH3Crosswalk

/-- The historical H3 triple equals the actual Neron--Tate Gram determinant
when its parameters are the three canonical heights of these points. -/
theorem h3_gramDet_eq {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Fin 2 → E.toAffine.Point) :
    gramDet (alturaCanonica (P 0)) (alturaCanonica (P 1))
      (alturaCanonica (P 0 + P 1)) = (gram P).det := by
  rw [Matrix.det_fin_two]
  change _ = emparelhamento (P 0) (P 0) * emparelhamento (P 1) (P 1) -
    emparelhamento (P 0) (P 1) * emparelhamento (P 1) (P 0)
  rw [emparelhamento_self, emparelhamento_self, emparelhamento_comm (P 1) (P 0)]
  unfold gramDet pairingJ emparelhamento
  ring

/-- Actual proof term for H3's exact strict inequality, specialized to a
genuine integral free basis of rank two. -/
theorem h3_gramDet_pos {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Fin 2 → E.toAffine.Point) (hP : BaseLivre P) :
    0 < gramDet (alturaCanonica (P 0)) (alturaCanonica (P 1))
      (alturaCanonica (P 0 + P 1)) := by
  rw [h3_gramDet_eq]
  exact gram_det_pos P hP

/-- Exact historical consumer applied to the new genuine proof term. -/
theorem h3_consumer {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Fin 2 → E.toAffine.Point) (hP : BaseLivre P) :
    0 < gramDet (alturaCanonica (P 0)) (alturaCanonica (P 1))
      (alturaCanonica (P 0 + P 1)) :=
  MCore.Heights.independent_of_positive_gram _ _ _ (h3_gramDet_pos P hP)

theorem rank_two_h3_exists (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : (postoMW E).toNat = 2) :
    ∃ P : Fin 2 → E.toAffine.Point, BaseLivre P ∧
      0 < gramDet (alturaCanonica (P 0)) (alturaCanonica (P 1))
        (alturaCanonica (P 0 + P 1)) := by
  have hb := ATK.BSDRegulatorLowRank.baseLivre_exists E
  rw [h] at hb
  obtain ⟨P,hP⟩ := hb
  exact ⟨P,hP,h3_consumer P hP⟩

/-- H3's three unconstrained real parameters do not universally satisfy
its premise. This does not refute the legitimate conditional theorem. -/
theorem not_universal_h3_pos : ¬ ∀ h1 h2 h12 : ℝ, 0 < gramDet h1 h2 h12 := by
  intro h
  have h0 := h 0 0 0
  norm_num [gramDet, pairingJ] at h0

end ATK.BSDGramDetH3Crosswalk

#print axioms ATK.BSDGramDetH3Crosswalk.h3_gramDet_eq
#print axioms ATK.BSDGramDetH3Crosswalk.h3_gramDet_pos
#print axioms ATK.BSDGramDetH3Crosswalk.h3_consumer
#print axioms ATK.BSDGramDetH3Crosswalk.rank_two_h3_exists
#print axioms ATK.BSDGramDetH3Crosswalk.not_universal_h3_pos
