import ATK.IntegracaoFCBSDMW
import ATK.BSDInvariantes
import Mathlib.LinearAlgebra.FreeModule.PID

namespace ATK.BSDRegulatorLowRank

open ATK.LigacaoBSD ATK.BSDInvariantes

/-- True rank zero (not truncated ENat.toNat of an infinite rank)
forces torsion even without any ellipticity or finite-generation assumption. -/
theorem torsion_of_exact_rank_zero {E : WeierstrassCurve ℚ}
    (h : postoMW E = 0) :
    ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point := by
  rw [postoMW, Cardinal.toENat_eq_zero] at h
  intro P
  exact (AddCommGroup.mem_torsion P).mpr
    (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ((rank_eq_zero_iff.mp h) P))

theorem regulador_of_exact_rank_zero {E : WeierstrassCurve ℚ}
    (h : postoMW E = 0) : regulador E = 1 :=
  regulador_of_torsao (by simp [h]) (torsion_of_exact_rank_zero h)

theorem rank_zero_torsion {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h0 : (postoMW E).toNat = 0) :
    ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point := by
  letI : AddGroup.FG E.toAffine.Point := ATK.MordellWeilGeral.mordellWeil_fg E
  have hf : AddCommGroup.freeRank E.toAffine.Point = 0 := by
    rw [ATK.IntegracaoFCBSD.postoMW_eq_freeRank E] at h0
    simpa using h0
  have ht := AddCommGroup.freeRank_eq_zero_iff.mp hf
  intro P
  exact (AddCommGroup.mem_torsion P).mpr (ht P)

/-- Actual elliptic-domain consumer of the old regulator theorem: the torsion
premise is supplied by the already-certified Mordell-Weil theorem. -/
theorem regulador_of_rank_zero {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h0 : (postoMW E).toNat = 0) : regulador E = 1 :=
  regulador_of_torsao h0 (rank_zero_torsion h0)

/-- Every elliptic curve over ℚ has a genuine lifted integral basis of its
Mordell-Weil group modulo torsion, of the exact rank used in regulador. -/
theorem baseLivre_exists (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ P : Fin (postoMW E).toNat → E.toAffine.Point, BaseLivre P := by
  classical
  letI : AddGroup.FG E.toAffine.Point := ATK.MordellWeilGeral.mordellWeil_fg E
  letI : AddGroup.FG (Livre E) := inferInstance
  letI : Module.Finite ℤ (Livre E) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : HasUniqueDiv (Livre E) := ⟨fun _ hn a b h =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h⟩
  let b := Module.finBasis ℤ (Livre E)
  have hd : Module.finrank ℤ (Livre E) = (postoMW E).toNat := by
    rw [ATK.IntegracaoFCBSD.postoMW_eq_freeRank E]
    simp only [ENat.toNat_natCast]
    rw [AddCommGroup.freeRank_def, ATK.PostoLivre.rank_eq_finrank]
  let b' : Module.Basis (Fin (postoMW E).toNat) ℤ (Livre E) :=
    b.reindex (finCongr hd)
  have hs : ∀ i : Fin (postoMW E).toNat, ∃ P : E.toAffine.Point,
      (QuotientAddGroup.mk P : Livre E) = b' i :=
    fun i => QuotientAddGroup.mk_surjective (b' i)
  choose P hP using hs
  refine ⟨P, ?_, ?_⟩
  · have he : (fun i => (QuotientAddGroup.mk (P i) : Livre E)) = b' := funext hP
    rw [he]
    exact b'.linearIndependent
  · have he : (fun i => (QuotientAddGroup.mk (P i) : Livre E)) = b' := funext hP
    rw [he, ← Submodule.span_int_eq_addSubgroupClosure, b'.span_eq, Submodule.top_toAddSubgroup]

/-- Rank-one regulator is the strictly positive canonical height of a
non-torsion generator of the genuine free quotient. -/
theorem regulador_pos_of_rank_one {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h1 : (postoMW E).toNat = 1) : 0 < regulador E := by
  classical
  have hb : ∃ P : Fin 1 → E.toAffine.Point, BaseLivre P := by
    have hb := baseLivre_exists E
    rw [h1] at hb
    exact hb
  have hn : hb.choose 0 ∉ AddCommGroup.torsion E.toAffine.Point := by
    intro ht
    have hz : (QuotientAddGroup.mk (hb.choose 0) : Livre E) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ht
    exact hb.choose_spec.1.ne_zero 0 hz
  unfold regulador
  rw [h1, reguladorN, dite_eq_left hb, Matrix.det_fin_one]
  change 0 < |emparelhamento (hb.choose 0) (hb.choose 0)|
  rw [emparelhamento_self, abs_of_nonneg (alturaCanonica_nonneg _)]
  exact lt_of_le_of_ne (alturaCanonica_nonneg _) (Ne.symm (fun hz =>
    hn ((alturaCanonica_eq_zero_iff _).mp hz)))

theorem regulador_pos_of_rank_le_one {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : (postoMW E).toNat ≤ 1) : 0 < regulador E := by
  rcases (show (postoMW E).toNat = 0 ∨ (postoMW E).toNat = 1 by omega) with h0 | h1
  · rw [regulador_of_rank_zero h0]
    norm_num
  · exact regulador_pos_of_rank_one h1

end ATK.BSDRegulatorLowRank

#print axioms ATK.BSDRegulatorLowRank.rank_zero_torsion
#print axioms ATK.BSDRegulatorLowRank.regulador_of_rank_zero
#print axioms ATK.BSDRegulatorLowRank.baseLivre_exists
#print axioms ATK.BSDRegulatorLowRank.regulador_pos_of_rank_one
#print axioms ATK.BSDRegulatorLowRank.regulador_pos_of_rank_le_one

#print axioms ATK.BSDRegulatorLowRank.torsion_of_exact_rank_zero
#print axioms ATK.BSDRegulatorLowRank.regulador_of_exact_rank_zero
