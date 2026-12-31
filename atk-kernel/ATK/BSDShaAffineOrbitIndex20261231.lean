import ATK.BSDShaMinimumSplittingDegree20261231
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The actual Kummer lift acts affinely on E[n]. Every orbit furnishes an
actual finite splitting extension of the given Sha class. The sum of
those arithmetic degrees is exactly the geometric torsion cardinality;
therefore every common divisor of splitting degrees divides that cardinal.
This is a genuine period-index bound, not an assumed global annihilator. -/
namespace ATK.BSDShaAffineOrbitIndex
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaSplittingField ATK.BSDShaMinimumSplittingDegree
open ATK.BSDEllipticCoboundaryContinuity ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticSelmerAffineRepresentation ATK.FiniteTorsionLayers
open scoped BigOperators

/-- The native affine action of a torsion-valued cocycle on actual E[n]. -/
noncomputable def affineAction (E : WeierstrassCurve ℚ) (n : ℕ) (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    MulAction (absoluteGaloisGroup ℚ) (TorsionPoint E n) where
  smul σ T := ⟨(g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + acao E σ T.val, by
    change n • ((g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + acao E σ T.val) = 0
    rw [nsmul_add, hg σ, ← map_nsmul, show n • T.val = 0 from T.property, map_zero, add_zero]⟩
  one_smul T := by
    apply Subtype.ext
    change (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) 1 + acao E 1 T.val = T.val
    have h := g.property.2 1 1
    rw [one_mul, ATK.BSDEllipticSelmerAffineRepresentation.action_one] at h
    have h0 := (add_eq_left.mp h.symm)
    rw [h0, zero_add, ATK.BSDEllipticSelmerAffineRepresentation.action_one]
  mul_smul σ τ T := by
    apply Subtype.ext
    change (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) (σ*τ) + acao E (σ*τ) T.val =
      (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ +
      acao E σ ((g : absoluteGaloisGroup ℚ → PontosBar E ℚ) τ + acao E τ T.val)
    rw [g.property.2, action_mul, map_add]
    abel

noncomputable def affineOrbitDegree (E : WeierstrassCurve ℚ) (n : ℕ) (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0)
    (T : TorsionPoint E n) : ℕ :=
  letI := affineAction E n g hg
  (MulAction.stabilizer (absoluteGaloisGroup ℚ) T).index

/-- Each actual affine orbit has a splitting field of precisely its orbit
degree: translate the cocycle by the coboundary of the chosen torsion point. -/
theorem affine_orbit_degree_realized (E : WeierstrassCurve ℚ) (n : ℕ)
    (a : sha E) (g : cociclos E)
    (hclass : QuotientAddGroup.mk' (cobordos E) g = a.val)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0)
    (T : TorsionPoint E n) : DegreeRealized E a (affineOrbitDegree E n g hg T) := by
  letI := affineAction E n g hg
  obtain ⟨b,hb⟩ := continuous_coboundary E T.val
  let f : cociclos E := g+b
  have hb0 : QuotientAddGroup.mk' (cobordos E) b = 0 :=
    (QuotientAddGroup.eq_zero_iff (N:=cobordos E) b).mpr ⟨T.val,hb⟩
  have hf : QuotientAddGroup.mk' (cobordos E) f = a.val := by
    change QuotientAddGroup.mk' (cobordos E) (g+b) = _
    rw [map_add,hclass,hb0]
    exact add_zero a.val
  have hstab : zeroSubgroup E f = MulAction.stabilizer (absoluteGaloisGroup ℚ) T := by
    ext σ
    rw [MulAction.mem_stabilizer_iff]
    change (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ +
      (b : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 ↔ σ • T = T
    rw [hb]
    constructor
    · intro h
      apply Subtype.ext
      change (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + acao E σ T.val = T.val
      have h' := congrArg (fun x : PontosBar E ℚ => x+T.val) h
      simpa only [zero_add,add_assoc,sub_add_cancel] using h'
    · intro h
      have he : (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + acao E σ T.val = T.val :=
        congrArg Subtype.val h
      calc
        (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + (acao E σ T.val - T.val) =
          ((g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ + acao E σ T.val) - T.val := by abel
        _ = 0 := by rw [he,sub_self]
  have hd : Module.finrank ℚ (splittingField E f) = affineOrbitDegree E n g hg T := by
    unfold affineOrbitDegree
    rw [IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ),
      splittingField_fixingSubgroup,hstab]
    rfl
  have hreal := canonical_degree_realized E a f hf
  rw [← splittingField_degree E f,hd] at hreal
  exact hreal

/-- A concrete arithmetic partition: the sum of all affine orbit degrees
of any n-torsion representative is exactly the size of E[n]. -/
theorem affine_orbit_degree_sum (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℕ),
      (∀ i, ∃ T : TorsionPoint E n, d i = affineOrbitDegree E n g hg T) ∧
      (∑ i, d i) = Nat.card (TorsionPoint E n) := by
  let G := absoluteGaloisGroup ℚ
  let T := TorsionPoint E n
  letI : MulAction G T := affineAction E n g hg
  letI : Finite T := pontosBar_n_torsion_finite E n hn
  letI : Fintype T := Fintype.ofFinite _
  let I := Quotient (MulAction.orbitRel G T)
  letI : Finite I := Finite.of_surjective (Quotient.mk (MulAction.orbitRel G T)) Quotient.mk_surjective
  letI : Fintype I := Fintype.ofFinite _
  letI (i : I) : Finite (G ⧸ MulAction.stabilizer G i.out) :=
    Finite.of_equiv (MulAction.orbit G i.out) (MulAction.orbitEquivQuotientStabilizer G i.out)
  letI (i : I) : Fintype (G ⧸ MulAction.stabilizer G i.out) := Fintype.ofFinite _
  let d := fun i : I => affineOrbitDegree E n g hg i.out
  refine ⟨I,inferInstance,d,fun i => ⟨i.out,rfl⟩,?_⟩
  have he := Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G T)
  rw [Fintype.card_sigma] at he
  simp only [Fintype.card_eq_nat_card] at he
  exact he.symm

/-- General period-index bound stated without postulating a chosen gcd:
EVERY common divisor of the actual finite splitting degrees must divide
the true cardinal of E[n]. A Kummer lift is obtained natively. -/
theorem common_splitting_divisor_dvd_geometric_torsion_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n m : ℕ) (hn : 0<n) (ha : n • a = 0)
    (hm : ∀ d, DegreeRealized E a d → m ∣ d) : m ∣ Nat.card (TorsionPoint E n) := by
  obtain ⟨g,_,hg,hclass⟩ := sha_n_lift E n hn a ha
  obtain ⟨I,hI,d,hd,hsum⟩ := affine_orbit_degree_sum E n hn g hg
  letI := hI
  rw [← hsum]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨T,hT⟩ := hd i
  rw [hT]
  exact hm _ (affine_orbit_degree_realized E n a g hclass hg T)

/-- Exact two-primary index bound. Universal dimension-two input is not
needed for this genuinely certified arithmetic subfamily. -/
theorem two_primary_common_divisor_dvd_four_power (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (k m : ℕ) (ha : (2^k : ℕ) • a = 0)
    (hm : ∀ d, DegreeRealized E a d → m ∣ d) : m ∣ 4^k := by
  have h := common_splitting_divisor_dvd_geometric_torsion_card E a (2^k) m
    (pow_pos (by decide) _) ha hm
  haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change m ∣ Nat.card (layer (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (2^k)) at h
  rw [ATK.BSDEllipticTwoTorsionCardinality.card_twoPowerTorsion] at h
  exact h

set_option pp.fullNames true
#print axioms affineAction
#print axioms affineOrbitDegree
#print axioms affine_orbit_degree_realized
#print axioms affine_orbit_degree_sum
#print axioms common_splitting_divisor_dvd_geometric_torsion_card
#print axioms two_primary_common_divisor_dvd_four_power
end ATK.BSDShaAffineOrbitIndex
