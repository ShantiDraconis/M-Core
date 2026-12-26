import ATK.MordellWeilGeral
import Mathlib.GroupTheory.Index

namespace MCore.BSD

/-- Genuine nonsingular Weierstrass elliptic curve over Q. -/
structure EllipticCurveQ where
  curve : WeierstrassCurve ℚ
  elliptic : IsUnit curve.Δ

instance (E : EllipticCurveQ) : E.curve.IsElliptic where
  isUnit := E.elliptic

end MCore.BSD

namespace P06.BSD.OpenMath
open MCore.BSD
abbrev RationalPointGroup (E : EllipticCurveQ) := E.curve.toAffine.Point
/-- Finite representatives for E(Q) modulo doubling. -/
structure DoublingRepresentativeSystem (E : EllipticCurveQ) where
  reps : Finset (RationalPointGroup E)
  cover :
    ∀ P : RationalPointGroup E,
      ∃ r ∈ reps, ∃ Q : RationalPointGroup E,
        P = r + 2 • Q

/-- Universal constructive producer: one finite representative system for every
elliptic curve over Q. -/
def WeakMordellWeilProducer : Type :=
  ∀ E : EllipticCurveQ, DoublingRepresentativeSystem E


noncomputable def weakMWWitness : WeakMordellWeilProducer := by
  intro E
  classical
  let G := RationalPointGroup E
  let D := (nsmulAddMonoidHom (α := G) 2).range
  letI : D.FiniteIndex := ATK.MordellWeilGeral.mordellWeilFraco E.curve inferInstance
  letI : Fintype (G ⧸ D) := Fintype.ofFinite _
  let f : (G ⧸ D) → G := fun q => Classical.choose (QuotientAddGroup.mk_surjective q)
  have hf (q : G ⧸ D) : (f q : G ⧸ D) = q := Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  refine ⟨Finset.univ.image f, fun P => ?_⟩
  let q : G ⧸ D := P
  let r : G := f q
  have hr : r ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  refine ⟨r, hr, ?_⟩
  have heq : (P : G ⧸ D) = (r : G ⧸ D) := (hf q).symm
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp heq
  change P - r ∈ (nsmulAddMonoidHom (α := G) 2).range at hm
  obtain ⟨Q, hQ⟩ := hm
  change 2 • Q = P - r at hQ
  exact ⟨Q, by rw [hQ]; abel⟩
#print axioms weakMWWitness
end P06.BSD.OpenMath
