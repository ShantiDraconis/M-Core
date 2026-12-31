import ATK.BSDTamagawaCollisionPrecision20261231
import ATK.BSDRefinada
import Mathlib.RingTheory.LocalRing.Quotient

namespace ATK.BSDTamagawaFiniteIndex
open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDRefinada ATK.BSDTamagawaCollisionPrecision ATK.BSDEllipticValuationComplement
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Algebra R K] [IsFractionRing R K] [DecidableEq K]
variable (v : Valuation K Γ) (hv : v.Integers R) (W : WeierstrassCurve K)

private theorem zero_mem : (0 : (W.minimal R).toAffine.Point) ∈ pontosE0 R W := by
  intro x y h hp
  cases hp

include hv in
private theorem nonintegral_mem {x y : K} (h : (W.minimal R).toAffine.Nonsingular x y)
    (hn : ¬ (v x ≤ 1 ∧ v y ≤ 1)) :
    Point.some x y h ∈ pontosE0 R W := by
  intro a b hh hp a' b' ha hb
  rw [Point.some.injEq] at hp
  have hxy := hp
  have hx : v x ≤ 1 := by rw [hxy.1, ← ha]; exact hv.map_le_one a'
  have hy : v y ≤ 1 := by rw [hxy.2, ← hb]; exact hv.map_le_one b'
  exact (hn ⟨hx,hy⟩).elim

noncomputable def residueLabel (I : Ideal R) :
    (W.minimal R).toAffine.Point → Option ((R ⧸ I) × (R ⧸ I))
  | .zero => none
  | .some x y _ =>
    if h : v x ≤ 1 ∧ v y ≤ 1 then
      some (Ideal.Quotient.mk I (hv.exists_of_le_one h.1).choose,
        Ideal.Quotient.mk I (hv.exists_of_le_one h.2).choose)
    else none

theorem label_none_mem (I : Ideal R) (P : (W.minimal R).toAffine.Point)
    (h : residueLabel R v hv W I P = none) : P ∈ pontosE0 R W := by
  cases P with
  | zero => exact zero_mem R W
  | some x y hs =>
    by_cases hb : v x ≤ 1 ∧ v y ≤ 1
    · simp [residueLabel,hb] at h
    · exact nonintegral_mem R v hv W hs hb

theorem equal_label_sub_mem (I : Ideal R)
    (hI : ∀ t : R, t ∈ I → v (algebraMap R K t) < v (W.minimal R).Δ)
    (hD : v (W.minimal R).Δ ≠ 0)
    (P Q : (W.minimal R).toAffine.Point)
    (he : residueLabel R v hv W I P = residueLabel R v hv W I Q) :
    P-Q ∈ AddSubgroup.closure (pontosE0 R W) := by
  classical
  by_cases hnone : residueLabel R v hv W I P = none
  · have hP := label_none_mem R v hv W I P hnone
    have hQ := label_none_mem R v hv W I Q (he ▸ hnone)
    exact (AddSubgroup.closure _).sub_mem (AddSubgroup.subset_closure hP)
      (AddSubgroup.subset_closure hQ)
  cases P with
  | zero => exact (hnone rfl).elim
  | some x y hh =>
    cases Q with
    | zero => exact (hnone he).elim
    | some a b hg =>
      have hp : v x ≤ 1 ∧ v y ≤ 1 := by
        by_contra hn
        exact hnone (by simp [residueLabel,hn])
      have hq : v a ≤ 1 ∧ v b ≤ 1 := by
        by_contra hn
        exact hnone (he.trans (by simp [residueLabel,hn]))
      simp only [residueLabel, dif_pos hp, dif_pos hq, Option.some.injEq, Prod.mk.injEq] at he
      have hdx := hI _ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he.1)
      have hdy := hI _ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he.2)
      simp only [map_sub, (hv.exists_of_le_one hp.1).choose_spec, (hv.exists_of_le_one hp.2).choose_spec,
        (hv.exists_of_le_one hq.1).choose_spec, (hv.exists_of_le_one hq.2).choose_spec, v.map_sub_swap] at hdx hdy
      have hw : IntegralCoefficients v (W.minimal R) := by
        constructor
        · rw [← integralModel_a₁_eq R]; exact hv.map_le_one _
        · rw [← integralModel_a₂_eq R]; exact hv.map_le_one _
        · rw [← integralModel_a₃_eq R]; exact hv.map_le_one _
        · rw [← integralModel_a₄_eq R]; exact hv.map_le_one _
        · rw [← integralModel_a₆_eq R]; exact hv.map_le_one _
      by_cases hEq : Point.some x y hh = Point.some a b hg
      · rw [hEq, sub_self]; exact (AddSubgroup.closure _).zero_mem
      obtain ⟨u,z,hu,hsub,hval⟩ := collision_at_discriminant_precision
        v (W.minimal R).toAffine hw hh hg hp.1 hq.1 hp.2 hD (by rwa [v.map_sub_swap]) (by rwa [v.map_sub_swap]) hEq
      rw [hsub]
      exact AddSubgroup.subset_closure (nonintegral_mem R v hv W hu (fun h => not_le_of_gt hval h.1))

include hv in
theorem finite_index_of_precision (I : Ideal R) [Finite (R ⧸ I)]
    (hI : ∀ t : R, t ∈ I → v (algebraMap R K t) < v (W.minimal R).Δ)
    (hD : v (W.minimal R).Δ ≠ 0) :
    0 < tamagawaLocal R W := by
  classical
  let H := AddSubgroup.closure (pontosE0 R W)
  let q : (W.minimal R).toAffine.Point → ((W.minimal R).toAffine.Point ⧸ H) := QuotientAddGroup.mk
  have hsurj : Function.Surjective q := QuotientAddGroup.mk_surjective
  let g := Function.surjInv hsurj
  have hg : Function.RightInverse g q := Function.rightInverse_surjInv hsurj
  have hinj : Function.Injective (fun x => residueLabel R v hv W I (g x)) := by
    intro x y he
    have hs := equal_label_sub_mem R v hv W I hI hD (g x) (g y) he
    have hq : q (g x) = q (g y) := QuotientAddGroup.eq_iff_sub_mem.mpr hs
    simpa only [hg x, hg y] using hq
  letI : Finite ((W.minimal R).toAffine.Point ⧸ H) := Finite.of_injective _ hinj
  exact Nat.pos_of_ne_zero H.index_ne_zero_of_finite

#print axioms finite_index_of_precision
end ATK.BSDTamagawaFiniteIndex
