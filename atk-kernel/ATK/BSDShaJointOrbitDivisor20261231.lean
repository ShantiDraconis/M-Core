import ATK.BSDShaAffineOrbitIndex20261231
import ATK.BSDShaPeriodSquareBounds20261231

/-! A single joint affine Galois action on the true product of geometric
torsion groups. Every joint orbit realizes a simultaneous arithmetic
splitting degree for the entire family of actual Sha classes. Their sum
gives an index divisibility bound, stronger than an upper bound on one field. -/
namespace ATK.BSDShaJointOrbitDivisor
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaSplittingField ATK.BSDShaAffineOrbitIndex
open ATK.BSDEllipticUniversalKummer ATK.BSDEllipticCoboundaryContinuity
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDShaPeriodSquareBounds
open scoped BigOperators

variable {I : Type}

def FamilyDegreeRealized (E : WeierstrassCurve ℚ) (a : I → sha E) (d : ℕ) : Prop :=
  ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
    FiniteDimensional ℚ L ∧ Module.finrank ℚ L=d ∧
    ∀ i, ∃ f : cociclos E, QuotientAddGroup.mk' (cobordos E) f = (a i).val ∧
      ∀ σ ∈ L.fixingSubgroup,
        (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0

noncomputable def jointAction (E : WeierstrassCurve ℚ) (n : I → ℕ) (g : I → cociclos E)
    (hg : ∀ i σ, n i • (g i : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    MulAction (absoluteGaloisGroup ℚ) (∀ i, TorsionPoint E (n i)) :=
  letI (i : I) := affineAction E (n i) (g i) (hg i)
  inferInstance

noncomputable def jointOrbitDegree (E : WeierstrassCurve ℚ) (n : I → ℕ)
    (g : I → cociclos E)
    (hg : ∀ i σ, n i • (g i : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0)
    (T : ∀ i, TorsionPoint E (n i)) : ℕ :=
  letI := jointAction E n g hg
  (MulAction.stabilizer (absoluteGaloisGroup ℚ) T).index

theorem joint_orbit_realized [Finite I] (E : WeierstrassCurve ℚ)
    (n : I → ℕ) (a : I → sha E) (g : I → cociclos E)
    (ha : ∀ i, QuotientAddGroup.mk' (cobordos E) (g i) = (a i).val)
    (hg : ∀ i σ, n i • (g i : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0)
    (T : ∀ i, TorsionPoint E (n i)) :
    FamilyDegreeRealized E a (jointOrbitDegree E n g hg T) := by
  let G := absoluteGaloisGroup ℚ
  letI := jointAction E n g hg
  let H := MulAction.stabilizer G T
  have hex (i : I) := continuous_coboundary E (T i).val
  choose b hb using hex
  let f (i : I) : cociclos E := g i+b i
  have hf (i : I) : QuotientAddGroup.mk' (cobordos E) (f i)=(a i).val := by
    have hb0 : QuotientAddGroup.mk' (cobordos E) (b i)=0 :=
      (QuotientAddGroup.eq_zero_iff (N:=cobordos E) (b i)).mpr ⟨(T i).val,hb i⟩
    change QuotientAddGroup.mk' (cobordos E) (g i+b i)=_
    rw [map_add,ha i,hb0]
    exact add_zero (a i).val
  have hH (σ : G) : σ ∈ H ↔ ∀ i, (f i : G → PontosBar E ℚ) σ=0 := by
    change σ ∈ MulAction.stabilizer G T ↔ _
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro h i
      have hT : (g i : G → PontosBar E ℚ) σ + acao E σ (T i).val = (T i).val := by
        exact congrArg (fun x : ∀ i, TorsionPoint E (n i) => (x i).val) h
      change (g i : G → PontosBar E ℚ) σ + (b i : G → PontosBar E ℚ) σ=0
      rw [hb i σ]
      calc
        _ = ((g i : G → PontosBar E ℚ) σ+acao E σ (T i).val)-(T i).val := by abel
        _ = 0 := by rw [hT,sub_self]
    · intro h
      funext i
      apply Subtype.ext
      change (g i : G → PontosBar E ℚ) σ+acao E σ (T i).val=(T i).val
      have hi := h i
      change (g i : G → PontosBar E ℚ) σ+(b i : G → PontosBar E ℚ) σ=0 at hi
      rw [hb i σ] at hi
      have he := congrArg (fun x : PontosBar E ℚ => x+(T i).val) hi
      simpa only [zero_add,add_assoc,sub_add_cancel] using he
  have hset : (H : Set G)=⋂ i, {σ : G | (f i : G → PontosBar E ℚ) σ=0} := by
    ext σ
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact hH σ
  let C : ClosedSubgroup G :=
    { toSubgroup := H
      isClosed' := by
        change IsClosed (H : Set G)
        rw [hset]
        exact isClosed_iInter fun i => (f i).property.1.isClosed_fiber 0 }
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.fixedField H
  have hfix : L.fixingSubgroup=H := InfiniteGalois.fixingSubgroup_fixedField C
  have hL : FiniteDimensional ℚ L := by
    apply (InfiniteGalois.isOpen_iff_finite _).mp
    rw [hfix]
    change IsOpen (H : Set G)
    rw [hset]
    exact isOpen_iInter_of_finite fun i => (f i).property.1.isOpen_fiber 0
  letI := hL
  refine ⟨L,hL,?_,?_⟩
  · unfold jointOrbitDegree
    rw [IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ),hfix]
    rfl
  · intro i
    refine ⟨f i,hf i,fun σ hσ => (hH σ).mp ?_ i⟩
    rwa [←hfix]

/-- Joint splitting degrees form an arithmetic partition of the actual
finite product of E[nᵢ]. Unlike independent field upper bounds,
this keeps the shared Galois stabilizer and every orbit. -/
theorem joint_degree_partition [Fintype I] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : I → ℕ) (hn : ∀ i, 0<n i) (a : I → sha E)
    (ha : ∀ i, n i • a i = 0) :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ),
      (∀ j, FamilyDegreeRealized E a (d j)) ∧
      (∑ j, d j)=∏ i, (n i)^2 := by
  have hex (i : I) := sha_n_lift E (n i) (hn i) (a i) (ha i)
  choose g hmem hg hclass using hex
  let G := absoluteGaloisGroup ℚ
  let T := ∀ i, TorsionPoint E (n i)
  letI : MulAction G T := jointAction E n g hg
  letI (i : I) : Finite (TorsionPoint E (n i)) := pontosBar_n_torsion_finite E (n i) (hn i)
  letI : Finite T := inferInstance
  letI : Fintype T := Fintype.ofFinite _
  let J := Quotient (MulAction.orbitRel G T)
  letI : Finite J := Finite.of_surjective (Quotient.mk (MulAction.orbitRel G T)) Quotient.mk_surjective
  letI : Fintype J := Fintype.ofFinite _
  letI (j : J) : Finite (G ⧸ MulAction.stabilizer G j.out) :=
    Finite.of_equiv (MulAction.orbit G j.out) (MulAction.orbitEquivQuotientStabilizer G j.out)
  letI (j : J) : Fintype (G ⧸ MulAction.stabilizer G j.out) := Fintype.ofFinite _
  let d := fun j : J => jointOrbitDegree E n g hg j.out
  refine ⟨J,inferInstance,d,fun j => joint_orbit_realized E n a g hclass hg j.out,?_⟩
  have he := Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G T)
  rw [Fintype.card_sigma] at he
  simp only [Fintype.card_eq_nat_card] at he
  have hT : Nat.card T = ∏ i, (n i)^2 := by
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl (fun i _ => actual_geometric_torsion_card_square E (n i) (hn i))
  exact he.symm.trans hT

/-- Every common divisor of the degrees splitting all classes divides the
product of the squared annihilators. In particular for prime-power
annihilators no extraneous prime can divide this simultaneous index. -/
theorem common_joint_divisor_dvd_product_square [Fintype I]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : I → ℕ) (a : I → sha E)
    (hn : ∀ i, 0<n i) (ha : ∀ i, n i • a i=0)
    (m : ℕ) (hm : ∀ d, FamilyDegreeRealized E a d → m ∣ d) :
    m ∣ ∏ i, (n i)^2 := by
  obtain ⟨J,hJ,d,hd,hsum⟩ := joint_degree_partition E n hn a ha
  letI := hJ
  rw [←hsum]
  exact Finset.dvd_sum fun j _ => hm _ (hd j)

set_option pp.fullNames true
#print axioms FamilyDegreeRealized
#print axioms jointAction
#print axioms jointOrbitDegree
#print axioms joint_orbit_realized
#print axioms joint_degree_partition
#print axioms common_joint_divisor_dvd_product_square
end ATK.BSDShaJointOrbitDivisor
