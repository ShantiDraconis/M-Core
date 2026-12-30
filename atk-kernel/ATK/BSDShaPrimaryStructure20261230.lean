import ATK.BSDShaPrimaryQuotients20261230
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.Finiteness
namespace ATK.BSDShaPrimaryStructure
open ATK.FiniteTorsionLayers ATK.BSDShaPrimaryQuotients
open Field Classical
variable (G : Type*) [AddCommGroup G]

abbrev imageLayer (p k : ℕ) : AddSubgroup (layer G p) :=
  (successiveMap G p k).range

/-- The successive p-quotients, viewed inside G[p], form a decreasing chain. -/
theorem imageLayer_succ_le (p k : ℕ) :
    imageLayer G p (k+1) ≤ imageLayer G p k := by
  intro z hz
  obtain ⟨y, rfl⟩ := hz
  refine ⟨⟨p • y.val, by
    change p^(k+1) • (p • y.val) = 0
    rw [← mul_nsmul, ← pow_succ']
    exact y.property⟩, ?_⟩
  apply Subtype.ext
  change p^k • (p • y.val) = p^(k+1) • y.val
  rw [← mul_nsmul, ← pow_succ']

noncomputable def precedingLayerEquivKernel (p k : ℕ) :
    layer G (p^k) ≃ (successiveMap G p k).ker where
  toFun x :=
    ⟨⟨x.val, by
      change p^(k+1) • x.val = 0
      rw [pow_succ, mul_nsmul]
      rw [show p^k • x.val = 0 from x.property,nsmul_zero]⟩,
      (successive_kernel_exact G p k _).mpr x.property⟩
  invFun x := ⟨x.val.val, (successive_kernel_exact G p k x.val).mp x.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl

theorem successive_card_identity (p k : ℕ) :
    Nat.card (layer G (p^(k+1))) =
      Nat.card (layer G (p^k)) * Nat.card (imageLayer G p k) := by
  rw [Nat.card_congr (precedingLayerEquivKernel G p k)]
  exact (AddSubgroup.card_ker_mul_card_range (successiveMap G p k)).symm

theorem imageLayer_card_antitone_step (p k : ℕ) (hf : Finite (layer G p)) :
    Nat.card (imageLayer G p (k+1)) ≤ Nat.card (imageLayer G p k) := by
  letI : Finite (layer G p) := hf
  exact Nat.card_le_card_of_injective
    (fun x : imageLayer G p (k+1) => (⟨x.val,imageLayer_succ_le G p k x.property⟩ : imageLayer G p k))
    (fun x y h => Subtype.ext (congrArg (fun z : imageLayer G p k => z.val) h))

/-- The minimal positive annihilator, when a uniform one exists, divides
every uniform annihilator. This does not assert that such an exponent exists. -/
theorem minimal_exponent {M : ℕ} (hM : 0<M) (h : ∀ x : G, M • x=0) :
    0 < AddMonoid.exponent G ∧ (∀ x : G, AddMonoid.exponent G • x=0) ∧
      AddMonoid.exponent G ∣ M := by
  exact ⟨AddMonoid.exponent_pos.mpr ⟨M,hM,h⟩,
    AddMonoid.exponent_nsmul_eq_zero,
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr h⟩

#print axioms imageLayer_succ_le
#print axioms precedingLayerEquivKernel
#print axioms successive_card_identity
#print axioms imageLayer_card_antitone_step
#print axioms minimal_exponent
end ATK.BSDShaPrimaryStructure
