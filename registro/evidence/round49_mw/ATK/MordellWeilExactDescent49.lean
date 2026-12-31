import ATK.MordellWeilNumero
import ClayBSDProof.MordellWeil.WeakNumberField
import Mathlib.GroupTheory.QuotientGroup.Basic

open scoped NumberField

namespace ATK.MordellWeilExactDescent49
open ATK.MordellWeilCorpo
variable {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] (R : Raizes K)

theorem two_le_kernel : (nsmulAddMonoidHom (α := Pt R) 2).range ≤ (phi R).ker := by
  rintro P ⟨Q,hQ⟩
  rw [← hQ, nsmulAddMonoidHom_apply, two_nsmul, AddMonoidHom.mem_ker, phi_eq_zero_iff]
  rw [phiE_add raiz₁, phiE_add raiz₂]
  exact ⟨cls_mul_self (delta_ne_zero raiz₁ Q),cls_mul_self (delta_ne_zero raiz₂ Q)⟩

theorem ker_exact : (phi R).ker = (nsmulAddMonoidHom (α := Pt R) 2).range :=
  le_antisymm nucleo_le (two_le_kernel R)

noncomputable def quotientEquiv : (Pt R ⧸ (nsmulAddMonoidHom (α := Pt R) 2).range) ≃+ (phi R).range := by
  rw [← ker_exact R]
  exact QuotientAddGroup.quotientKerEquivRange (phi R)

theorem card_exact : Nat.card (Pt R ⧸ (nsmulAddMonoidHom (α := Pt R) 2).range) =
    Nat.card (phi R).range := Nat.card_congr (quotientEquiv R).toEquiv

theorem finite_index_iff_image :
    (nsmulAddMonoidHom (α := Pt R) 2).range.FiniteIndex ↔ (Set.range (phi R)).Finite := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient, (quotientEquiv R).toEquiv.finite_iff]
  rw [← AddMonoidHom.coe_range]
  constructor
  · intro h
    letI := h
    exact Set.toFinite _
  · intro h
    exact h.to_subtype

variable [NumberField K]
theorem material_finiteness : (Set.range (phi R)).Finite := ATK.MordellWeilNumero.finito_phi R
theorem replay : (nsmulAddMonoidHom (α := Pt R) 2).range.FiniteIndex :=
  fraco_de_finito (material_finiteness R)
end ATK.MordellWeilExactDescent49
#print axioms ATK.MordellWeilExactDescent49.two_le_kernel
#print axioms ATK.MordellWeilExactDescent49.ker_exact
#print axioms ATK.MordellWeilExactDescent49.quotientEquiv
#print axioms ATK.MordellWeilExactDescent49.card_exact
#print axioms ATK.MordellWeilExactDescent49.finite_index_iff_image
#print axioms ATK.MordellWeilExactDescent49.material_finiteness
#print axioms ATK.MordellWeilExactDescent49.replay

namespace ClayBSDProof.MordellWeil.ExactDescent49
open ClayBSDProof.MordellWeil.Field
variable {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] (R : Raizes K)

theorem two_le_kernel : (nsmulAddMonoidHom (α := Pt R) 2).range ≤ (phi R).ker := by
  rintro P ⟨Q,hQ⟩
  rw [← hQ, nsmulAddMonoidHom_apply, two_nsmul, AddMonoidHom.mem_ker, phi_eq_zero_iff]
  rw [phiE_add raiz₁, phiE_add raiz₂]
  exact ⟨cls_mul_self (delta_ne_zero raiz₁ Q),cls_mul_self (delta_ne_zero raiz₂ Q)⟩

theorem ker_exact : (phi R).ker = (nsmulAddMonoidHom (α := Pt R) 2).range :=
  le_antisymm nucleo_le (two_le_kernel R)

noncomputable def quotientEquiv : (Pt R ⧸ (nsmulAddMonoidHom (α := Pt R) 2).range) ≃+ (phi R).range := by
  rw [← ker_exact R]
  exact QuotientAddGroup.quotientKerEquivRange (phi R)

theorem card_exact : Nat.card (Pt R ⧸ (nsmulAddMonoidHom (α := Pt R) 2).range) =
    Nat.card (phi R).range := Nat.card_congr (quotientEquiv R).toEquiv

theorem finite_index_iff_image :
    (nsmulAddMonoidHom (α := Pt R) 2).range.FiniteIndex ↔ (Set.range (phi R)).Finite := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient, (quotientEquiv R).toEquiv.finite_iff]
  rw [← AddMonoidHom.coe_range]
  constructor
  · intro h
    letI := h
    exact Set.toFinite _
  · intro h
    exact h.to_subtype

variable [NumberField K]
theorem material_finiteness : (Set.range (phi R)).Finite := ClayBSDProof.MordellWeil.WeakNumberField.finito_phi R
theorem replay : (nsmulAddMonoidHom (α := Pt R) 2).range.FiniteIndex :=
  fraco_de_finito (material_finiteness R)
end ClayBSDProof.MordellWeil.ExactDescent49
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.two_le_kernel
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.ker_exact
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.quotientEquiv
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.card_exact
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.finite_index_iff_image
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.material_finiteness
#print axioms ClayBSDProof.MordellWeil.ExactDescent49.replay
