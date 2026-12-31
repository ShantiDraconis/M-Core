import ATK.BSDShaSplittingField20261231
import ATK.BSDEllipticUniversalKummer20261230
import ATK.BSDEllipticUniversalTorsionCardinality20261230

/-! Minimum arithmetic splitting degree in the genuine point-cohomology
Sha. The minimum ranges over actual finite extensions and relative
coboundaries, not arbitrary cocycle representatives. A native Kummer
lift gives a polynomial-size bound in the exact geometric torsion
cardinality. No global Sha-finiteness or BSD formula is assumed. -/
namespace ATK.BSDShaMinimumSplittingDegree
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaRelativeDegree ATK.BSDShaSplittingField
open ATK.BSDEllipticCoboundaryContinuity ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticSelmerAffineRepresentation
open ATK.BSDEllipticUniversalTorsionCardinality ATK.FiniteTorsionLayers
open scoped BigOperators

/-- A realization of an arithmetic degree uses the original class and the
actual relative coboundary in the absolute Galois fixing subgroup. -/
def DegreeRealized (E : WeierstrassCurve ℚ) (a : sha E) (d : ℕ) : Prop :=
  ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (f : cociclos E) (Q : PontosBar E ℚ),
    FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧
    QuotientAddGroup.mk' (cobordos E) f = a.val ∧
    ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q-Q

/-- Any representative canonically realizes a degree, without normality. -/
theorem canonical_degree_realized (E : WeierstrassCurve ℚ) (a : sha E)
    (f : cociclos E) (hf : QuotientAddGroup.mk' (cobordos E) f = a.val) :
    DegreeRealized E a (Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ))) := by
  refine ⟨splittingField E f, f, 0, splittingField_finite E f,
    splittingField_degree E f, hf, ?_⟩
  intro σ hσ
  rw [splittingField_fixingSubgroup] at hσ
  change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 at hσ
  simpa only [map_zero,sub_zero] using hσ

theorem degree_realized_exists (E : WeierstrassCurve ℚ) (a : sha E) :
    ∃ d, DegreeRealized E a d := by
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk'_surjective (cobordos E) a.val
  exact ⟨_, canonical_degree_realized E a f hf⟩

noncomputable def minDegree (E : WeierstrassCurve ℚ) (a : sha E) : ℕ :=
  Nat.find (degree_realized_exists E a)

theorem minDegree_realized (E : WeierstrassCurve ℚ) (a : sha E) :
    DegreeRealized E a (minDegree E a) := Nat.find_spec (degree_realized_exists E a)

theorem minDegree_le (E : WeierstrassCurve ℚ) (a : sha E) {d : ℕ}
    (hd : DegreeRealized E a d) : minDegree E a ≤ d := Nat.find_min' _ hd

theorem degree_realized_pos (E : WeierstrassCurve ℚ) (a : sha E) {d : ℕ}
    (hd : DegreeRealized E a d) : 0 < d := by
  obtain ⟨L,f,Q,hL,rfl,hf,hQ⟩ := hd
  letI := hL
  exact Module.finrank_pos

theorem minDegree_pos (E : WeierstrassCurve ℚ) (a : sha E) : 0 < minDegree E a :=
  degree_realized_pos E a (minDegree_realized E a)

theorem period_dvd_realized_degree (E : WeierstrassCurve ℚ) (a : sha E) {d : ℕ}
    (hd : DegreeRealized E a d) : addOrderOf a ∣ d := by
  obtain ⟨L,f,Q,hL,rfl,hf,hQ⟩ := hd
  letI := hL
  exact sha_order_dvd_splitting_degree E L a f hf Q hQ

theorem period_dvd_minDegree (E : WeierstrassCurve ℚ) (a : sha E) :
    addOrderOf a ∣ minDegree E a :=
  period_dvd_realized_degree E a (minDegree_realized E a)

/-- Relative coboundary correction produces a cohomologous representative
whose canonical splitting field is a subfield of the given extension.
This is a divisibility result, not merely a cardinal inequality. -/
theorem canonical_subfield_of_relative_split (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (f : cociclos E) (Q : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q-Q) :
    ∃ g : cociclos E, QuotientAddGroup.mk' (cobordos E) g =
      QuotientAddGroup.mk' (cobordos E) f ∧ splittingField E g ≤ L ∧
      Module.finrank ℚ (splittingField E g) ∣ Module.finrank ℚ L := by
  obtain ⟨b,hb⟩ := continuous_coboundary E Q
  let g : cociclos E := f-b
  have hbmem : b ∈ cobordos E := ⟨Q,hb⟩
  have hb0 : QuotientAddGroup.mk' (cobordos E) b = 0 :=
    (QuotientAddGroup.eq_zero_iff (N:=cobordos E) b).mpr hbmem
  have hg : QuotientAddGroup.mk' (cobordos E) g = QuotientAddGroup.mk' (cobordos E) f := by
    change QuotientAddGroup.mk' (cobordos E) (f-b) = _
    rw [map_sub,hb0,sub_zero]
  have hsub : L.fixingSubgroup ≤ zeroSubgroup E g := by
    intro σ hσ
    change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ -
      (b : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
    exact sub_eq_zero.mpr ((hQ σ hσ).trans (hb σ).symm)
  have hle : splittingField E g ≤ L := by
    unfold splittingField
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact IntermediateField.fixedField_le hsub
  exact ⟨g,hg,hle,IntermediateField.finrank_dvd_of_le_right hle⟩

/-- The minimum degree is attained by the canonical zero-subgroup field of
some representative. This is the precise minimized replacement for the
false uniform bound over all representatives refuted in round 530. -/
theorem minimum_image_attained (E : WeierstrassCurve ℚ) (a : sha E) :
    ∃ f : cociclos E, QuotientAddGroup.mk' (cobordos E) f = a.val ∧
      minDegree E a = Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ)) := by
  obtain ⟨L,f,Q,hL,hdeg,hf,hQ⟩ := minDegree_realized E a
  letI := hL
  obtain ⟨g,hg,hle,_⟩ := canonical_subfield_of_relative_split E L f Q hQ
  have hga := hg.trans hf
  have h1 := minDegree_le E a (canonical_degree_realized E a g hga)
  have h2 : Nat.card (Set.range (g : absoluteGaloisGroup ℚ → PontosBar E ℚ)) ≤ minDegree E a := by
    rw [← splittingField_degree E g, ← hdeg]
    exact IntermediateField.finrank_le_of_le_right hle
  exact ⟨g,hga,le_antisymm h1 h2⟩

theorem minDegree_le_representative_image (E : WeierstrassCurve ℚ) (a : sha E)
    (f : cociclos E) (hf : QuotientAddGroup.mk' (cobordos E) f = a.val) :
    minDegree E a ≤ Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ)) :=
  minDegree_le E a (canonical_degree_realized E a f hf)

/-- The true n-torsion representative provided by the already certified
geometric Kummer lift supplies a concrete small, generally nonnormal,
trivializing field. This avoids adjoining every affine automorphism. -/
theorem minimum_le_geometric_torsion_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (ha : n • a = 0) :
    minDegree E a ≤ Nat.card (TorsionPoint E n) := by
  obtain ⟨g,_,hg,hclass⟩ := sha_n_lift E n hn a ha
  letI : Finite (TorsionPoint E n) := pontosBar_n_torsion_finite E n hn
  let j : Set.range (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) → TorsionPoint E n :=
    fun x => ⟨x.val, by obtain ⟨σ,hσ⟩ := x.property; rw [← hσ]; exact hg σ⟩
  have hj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun T : TorsionPoint E n => T.val) h)
  exact (minDegree_le_representative_image E a g hclass).trans (Nat.card_le_card_of_injective j hj)

/-- Native two-power parameter, no general unproved prime-dimension premise. -/
theorem two_primary_minDegree_exact_bounds (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (k : ℕ) (ha : addOrderOf a = 2^k) :
    2^k ∣ minDegree E a ∧ 2^k ≤ minDegree E a ∧ minDegree E a ≤ 4^k := by
  have hd := period_dvd_minDegree E a
  rw [ha] at hd
  have hk : 0 < (2:ℕ)^k := pow_pos (by decide) _
  have hz : (2^k : ℕ) • a = 0 := by rw [← ha]; exact addOrderOf_nsmul_eq_zero a
  have hbound := minimum_le_geometric_torsion_card E a (2^k) hk hz
  haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change minDegree E a ≤ Nat.card (layer (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (2^k)) at hbound
  rw [ATK.BSDEllipticTwoTorsionCardinality.card_twoPowerTorsion] at hbound
  exact ⟨hd,Nat.le_of_dvd (minDegree_pos E a) hd,hbound⟩

/-- Unconditional exact symbolic upper bound for every positive period,
with the actual prime dimensions still exposed, rather than assuming p². -/
theorem minimum_le_exact_prime_rank_product (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (ha : n • a = 0) :
    minDegree E a ≤ ∏ p ∈ n.factorization.support,
      p^((primeRank (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point p)*(n.factorization p)) := by
  have hbound := minimum_le_geometric_torsion_card E a n hn ha
  haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change minDegree E a ≤ Nat.card (layer (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point n) at hbound
  rw [elliptic_card_factorization_rank _ n hn.ne'] at hbound
  exact hbound

set_option pp.fullNames true
#print axioms degree_realized_exists
#print axioms minDegree
#print axioms minDegree_realized
#print axioms minDegree_le
#print axioms degree_realized_pos
#print axioms minDegree_pos
#print axioms period_dvd_realized_degree
#print axioms period_dvd_minDegree
#print axioms canonical_degree_realized
#print axioms canonical_subfield_of_relative_split
#print axioms minimum_image_attained
#print axioms minDegree_le_representative_image
#print axioms minimum_le_geometric_torsion_card
#print axioms two_primary_minDegree_exact_bounds
#print axioms minimum_le_exact_prime_rank_product
end ATK.BSDShaMinimumSplittingDegree
