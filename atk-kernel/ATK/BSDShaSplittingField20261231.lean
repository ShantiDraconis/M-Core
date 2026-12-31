import ATK.BSDShaRelativeDegree20261231
import Mathlib.FieldTheory.Galois.Infinite

/-! Construct the actual finite splitting field of a geometric cocycle by
its zero stabilizer. Its degree is exactly the cardinal of the cocycle's
image: no finite extension is selected arbitrarily. -/
namespace ATK.BSDShaSplittingField
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaRelativeDegree

private theorem action_one (E : WeierstrassCurve ℚ) (P : PontosBar E ℚ) :
    acao E 1 P = P := by cases P <;> rfl

private theorem cocycle_one (E : WeierstrassCurve ℚ) (f : cociclos E) :
    (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) 1 = 0 := by
  have h := f.property.2 1 1
  rw [one_mul, action_one] at h
  exact add_left_cancel (show _ + _ = _ + 0 by simpa only [add_zero] using h.symm)

/-- Kernel of the affine cocycle as an actual absolute Galois subgroup. -/
noncomputable def zeroSubgroup (E : WeierstrassCurve ℚ) (f : cociclos E) :
    Subgroup (absoluteGaloisGroup ℚ) where
  carrier := {σ | (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0}
  one_mem' := cocycle_one E f
  mul_mem' := by
    intro σ τ hσ hτ
    change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 at hσ
    change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) τ = 0 at hτ
    change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) (σ*τ) = 0
    rw [f.property.2, hσ, hτ, map_zero, add_zero]
  inv_mem' := by
    intro σ hσ
    change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 at hσ
    have he := f.property.2 σ⁻¹ σ
    rw [inv_mul_cancel, cocycle_one E f, hσ, map_zero, add_zero] at he
    exact he.symm

noncomputable def zeroClosedSubgroup (E : WeierstrassCurve ℚ) (f : cociclos E) :
    ClosedSubgroup (absoluteGaloisGroup ℚ) where
  toSubgroup := zeroSubgroup E f
  isClosed' := f.property.1.isClosed_fiber 0

noncomputable def splittingField (E : WeierstrassCurve ℚ) (f : cociclos E) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.fixedField (zeroSubgroup E f)

theorem splittingField_fixingSubgroup (E : WeierstrassCurve ℚ) (f : cociclos E) :
    (splittingField E f).fixingSubgroup = zeroSubgroup E f :=
  InfiniteGalois.fixingSubgroup_fixedField (zeroClosedSubgroup E f)

theorem splittingField_finite (E : WeierstrassCurve ℚ) (f : cociclos E) :
    FiniteDimensional ℚ (splittingField E f) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [splittingField_fixingSubgroup]
  exact f.property.1.isOpen_fiber 0

/-- The exact degree of the constructed finite geometric splitting field is
the number of distinct cocycle values, without a normality hypothesis. -/
theorem splittingField_degree (E : WeierstrassCurve ℚ) (f : cociclos E) :
    Module.finrank ℚ (splittingField E f) =
      Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ)) := by
  let G := absoluteGaloisGroup ℚ
  let P := PontosBar E ℚ
  let F : G → P := f
  let H := zeroSubgroup E f
  have hr (σ τ : G) : F σ = F τ ↔ QuotientGroup.leftRel H σ τ := by
    rw [QuotientGroup.leftRel_apply]
    have he : F τ = F σ + acao E σ (F (σ⁻¹*τ)) := by
      have h := f.property.2 σ (σ⁻¹*τ)
      simpa only [mul_inv_cancel_left] using h
    change F σ = F τ ↔ F (σ⁻¹*τ) = 0
    constructor
    · intro h
      rw [←h] at he
      have hz : acao E σ (F (σ⁻¹*τ)) = 0 :=
        add_left_cancel (show _ + _ = _ + 0 by simpa only [add_zero] using he.symm)
      apply (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine)
        ((gal σ).restrictScalars ℚ).toAlgHom)
      change acao E σ (F (σ⁻¹*τ)) = acao E σ 0
      rw [hz,map_zero]
    · intro hz
      rw [hz,map_zero,add_zero] at he
      exact he.symm
  let A : G ⧸ H → Set.range F := Quotient.lift
    (fun σ => ⟨F σ,⟨σ,rfl⟩⟩) (fun σ τ h => Subtype.ext ((hr σ τ).mpr h))
  have hinj : Function.Injective A := by
    intro q r
    induction q using Quotient.inductionOn with
    | h σ =>
      induction r using Quotient.inductionOn with
      | h τ =>
        intro he
        apply Quotient.sound
        exact (hr σ τ).mp (congrArg Subtype.val he)
  have hsurj : Function.Surjective A := by
    rintro ⟨p,σ,rfl⟩
    exact ⟨(σ : G ⧸ H),rfl⟩
  let e := Equiv.ofBijective A ⟨hinj,hsurj⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ), splittingField_fixingSubgroup]
  exact Nat.card_congr e

/-- Every actual Sha class admits a concrete finite extension with a degree
that is exactly the finite number of cocycle values and kills the class. -/
theorem sha_concrete_splitting_field (E : WeierstrassCurve ℚ) (a : sha E) :
    ∃ (f : cociclos E) (L : IntermediateField ℚ (AlgebraicClosure ℚ)),
      QuotientAddGroup.mk' (cobordos E) f = a.val ∧
      FiniteDimensional ℚ L ∧
      L = splittingField E f ∧
      (∀ σ ∈ L.fixingSubgroup, (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      Module.finrank ℚ L = Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ)) ∧
      addOrderOf a ∣ Module.finrank ℚ L := by
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk'_surjective (cobordos E) a.val
  let L := splittingField E f
  letI := splittingField_finite E f
  have hz (σ : absoluteGaloisGroup ℚ) (hσ : σ ∈ L.fixingSubgroup) :
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 := by
    rw [splittingField_fixingSubgroup E f] at hσ
    exact hσ
  refine ⟨f,L,hf,inferInstance,rfl,hz,splittingField_degree E f,?_⟩
  exact sha_order_dvd_splitting_degree E L a f hf 0 (fun σ hσ => by rw [hz σ hσ,map_zero,sub_zero])

/-- Exact geometric orbit count of a continuous coboundary; translation
cannot decrease or increase the cardinality of the orbit. -/
theorem coboundary_image_card_eq_point_orbit (E : WeierstrassCurve ℚ)
    (P : PontosBar E ℚ) (f : cociclos E)
    (hf : ∀ σ, (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ P - P) :
    Nat.card (Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ)) =
    Nat.card (Set.range (fun σ : absoluteGaloisGroup ℚ => acao E σ P)) := by
  let e : Set.range (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) ≃
      Set.range (fun σ : absoluteGaloisGroup ℚ => acao E σ P) :=
    { toFun := fun x => ⟨x.val + P, by
        obtain ⟨σ,hσ⟩ := x.property
        refine ⟨σ,?_⟩
        change acao E σ P = x.val+P
        rw [← hσ,hf,sub_add_cancel]⟩
      invFun := fun x => ⟨x.val - P, by
        obtain ⟨σ,hσ⟩ := x.property
        refine ⟨σ,?_⟩
        change acao E σ P = x.val at hσ
        rw [hf,hσ]⟩
      left_inv := fun x => Subtype.ext (by dsimp; abel)
      right_inv := fun x => Subtype.ext (by dsimp; abel) }
  exact Nat.card_congr e

set_option pp.fullNames true
#print axioms ATK.BSDShaRelativeDegree.degree_kills_relative_cocycle
#print axioms ATK.BSDShaRelativeDegree.degree_kills_relative_class
#print axioms ATK.BSDShaRelativeDegree.sha_order_dvd_splitting_degree
#print axioms ATK.BSDShaRelativeDegree.no_small_splitting_field_for_prime_order
#print axioms ATK.BSDShaRelativeDegree.sha_eq_zero_of_coprime_splitting_degrees
#print axioms ATK.BSDShaRelativeDegree.prime_power_splitting_degree
#print axioms zeroSubgroup
#print axioms zeroClosedSubgroup
#print axioms splittingField_fixingSubgroup
#print axioms splittingField_finite
#print axioms splittingField_degree
#print axioms sha_concrete_splitting_field
#print axioms coboundary_image_card_eq_point_orbit
end ATK.BSDShaSplittingField
