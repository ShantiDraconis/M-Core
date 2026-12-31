import ATK.FiniteTorsionLayers
import ATK.MordellWeilGeral
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! Exact cardinal of G/nG by the free×finite decomposition. In particular
this consumes the established Mordell--Weil finite-generation theorem
and does not assume anything about the finiteness of Sha. -/
open Field Classical Module
open scoped DirectSum nonZeroDivisors
namespace ATK.BSDMordellWeilQuotientCardinality
open ATK.FiniteTorsionLayers
variable {A T G : Type*} [AddCommGroup A] [AddCommGroup T] [AddCommGroup G]

def layerCongr (e : A ≃+ T) (n : ℕ) : layer A n ≃ layer T n where
  toFun x := ⟨e x.val,by
    change n • e x.val = 0
    rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,by
    change n • e.symm x.val = 0
    rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

def layerProd (n : ℕ) : layer (A × T) n ≃ layer A n × layer T n where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val), Prod.ext x.1.property x.2.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := rfl

theorem range_prod (n : ℕ) :
    (nsmulAddMonoidHom (α:=A×T) n).range =
    ((nsmulAddMonoidHom (α:=A) n).range.prod (nsmulAddMonoidHom (α:=T) n).range) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.1,rfl⟩,⟨y.2,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha hb⟩

theorem finite_group_index_eq_card_layer [Finite T] (n : ℕ) :
    (nsmulAddMonoidHom (α:=T) n).range.index = Nat.card (layer T n) := by
  let f := nsmulAddMonoidHom (α:=T) n
  have h₁ := AddSubgroup.card_ker_mul_card_range f
  have h₂ := f.range.card_mul_index
  apply Nat.mul_left_cancel (show 0 < Nat.card f.range from Nat.card_pos)
  change Nat.card f.range * f.range.index = Nat.card f.range * Nat.card f.ker
  rw [h₂,Nat.mul_comm (Nat.card f.range),h₁]

theorem finite_group_finrank_zero [Finite T] : Module.finrank ℤ T = 0 := by
  apply Module.finrank_eq_zero_of_not_faithfulSMul
  intro h
  letI : FaithfulSMul ℤ T := h
  have hkill (x : T) : (Nat.card T : ℤ) • x = (0:ℤ) • x := by
    simp only [natCast_zsmul,zero_smul]
    exact card_nsmul_eq_zero'
  have hz : (Nat.card T : ℤ) = 0 := eq_of_smul_eq_smul hkill
  have hpos : 0 < Nat.card T := Nat.card_pos
  exact (Nat.ne_of_gt hpos) (by exact_mod_cast hz)

theorem card_free_layer [Module.Free ℤ A] {n : ℕ} (hn : 0<n) :
    Nat.card (layer A n) = 1 := by
  have hi := AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (M:=A) hn.ne'
  letI : Unique (layer A n) :=
    { default := 0
      uniq := fun x => by
        apply Subtype.ext
        apply hi
        change n • x.val = n • (0 : A)
        rw [nsmul_zero]
        exact x.property }
  simp

/-- Projection kills only finite torsion, so quotienting by its kernel
preserves rank. This avoids incorrectly asking that finite T be free. -/
theorem finrank_prod_finite_right [Finite T] :
    Module.finrank ℤ (A × T) = Module.finrank ℤ A := by
  let f : (A × T) →ₗ[ℤ] A := LinearMap.fst ℤ A T
  have hsurj : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  have hker : f.ker ≤ Submodule.torsion ℤ (A × T) := by
    intro x hx
    have hx₁ : x.1 = 0 := hx
    have hn : (Nat.card T : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α:=T)).ne'
    change ∃ a : ℤ⁰, a • x = 0
    refine ⟨⟨Nat.card T,mem_nonZeroDivisors_of_ne_zero hn⟩,?_⟩
    change (Nat.card T : ℤ) • x = 0
    rw [natCast_zsmul]
    apply Prod.ext
    · change Nat.card T • x.1 = 0
      rw [hx₁,nsmul_zero]
    · exact card_nsmul_eq_zero'
  exact (finrank_quotient_eq_of_le_torsion hker).symm.trans
    (f.quotKerEquivOfSurjective hsurj).finrank_eq

theorem product_formula [Module.Free ℤ A] [Module.Finite ℤ A] [Finite T] {n : ℕ}
    (hn : 0<n) :
    (nsmulAddMonoidHom (α:=A×T) n).range.index =
      n ^ Module.finrank ℤ (A×T) * Nat.card (layer (A×T) n) := by
  rw [range_prod (A:=A) (T:=T),AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul A n, finite_group_index_eq_card_layer (T:=T) n,
    finrank_prod_finite_right (A:=A) (T:=T),
    Nat.card_congr (layerProd (A:=A) (T:=T) n),Nat.card_prod,card_free_layer (A:=A) hn,one_mul]

theorem fg_index_formula [AddGroup.FG G] {n : ℕ} (hn : 0<n) :
    (nsmulAddMonoidHom (α:=G) n).range.index =
      n ^ Module.finrank ℤ G * Nat.card (layer G n) := by
  classical
  obtain ⟨r,ι,fi,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : Fintype ι := fi
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite (⨁ i, ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α:=G) n).range.index =
      (nsmulAddMonoidHom (α:=((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i))) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom] using
      (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α:=G) n).range f).symm
  rw [hidx, product_formula hn, ← f.toIntLinearEquiv.finrank_eq,
    ← Nat.card_congr (layerCongr f n)]

open ATK.LigacaoBSD
theorem mw_quotient_cardinality (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {n : ℕ} (hn : 0<n) :
    Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α:=E.toAffine.Point) n).range) =
      n ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point n) := by
  letI : AddGroup.FG E.toAffine.Point := ATK.MordellWeilGeral.mordellWeil_fg E
  exact fg_index_formula hn

set_option pp.fullNames true
#print axioms layerCongr
#print axioms layerProd
#print axioms range_prod
#print axioms finite_group_index_eq_card_layer
#print axioms finite_group_finrank_zero
#print axioms card_free_layer
#print axioms finrank_prod_finite_right
#print axioms product_formula
#print axioms fg_index_formula
#print axioms mw_quotient_cardinality
end ATK.BSDMordellWeilQuotientCardinality
