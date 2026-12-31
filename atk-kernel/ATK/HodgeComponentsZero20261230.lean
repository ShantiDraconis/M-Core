import ATK.HodgeOfficialVanishing
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeOfficialVanishing ATK.Conditional.Hodge
open scoped BigOperators
namespace ATK.HodgeComponentsZero20261230

noncomputable def Hsing0ComponentsEquiv (T : TopCat.{0}) :
    Hsing T 0 ≃ₗ[ℚ] (ZerothHomotopy T →₀ ℚ) :=
  ((T.singularHomology₀Iso (ModuleCat.of ℚ ℚ)) ≪≫
    colimit.isoColimitCocone ⟨_, ModuleCat.finsuppCoconeIsColimit ℚ ℚ (ZerothHomotopy T)⟩).toLinearEquiv

noncomputable def componentCoordinate (T : TopCat.{0}) (i : ZerothHomotopy T) :
    H2p T 0 →ₗ[ℚ] ℚ where
  toFun a := a ((Hsing0ComponentsEquiv T).symm (Finsupp.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def componentClass (T : TopCat.{0}) (i : ZerothHomotopy T) : H2p T 0 :=
  (Finsupp.lapply i).comp (Hsing0ComponentsEquiv T).toLinearMap

theorem componentCoordinate_self (T : TopCat.{0}) (i : ZerothHomotopy T) :
    componentCoordinate T i (componentClass T i) = 1 := by
  change (Hsing0ComponentsEquiv T ((Hsing0ComponentsEquiv T).symm (Finsupp.single i 1))) i = 1
  simp

theorem componentCoordinate_other (T : TopCat.{0}) (i j : ZerothHomotopy T) (h : i ≠ j) :
    componentCoordinate T j (componentClass T i) = 0 := by
  change (Hsing0ComponentsEquiv T ((Hsing0ComponentsEquiv T).symm (Finsupp.single j 1))) i = 0
  simp [Ne.symm h]

theorem componentCoordinates_injective (T : TopCat.{0}) {a b : H2p T 0}
    (h : ∀ i, componentCoordinate T i a = componentCoordinate T i b) : a = b := by
  let e := Hsing0ComponentsEquiv T
  have he : a.comp e.symm.toLinearMap = b.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i q
    change a (e.symm (Finsupp.single i q)) = b (e.symm (Finsupp.single i q))
    have hq : Finsupp.single i q = q • Finsupp.single i (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq]
    simp only [map_smul]
    exact congrArg (fun x : ℚ => q • x) (h i)
  ext x
  have h' := LinearMap.congr_fun he (e x)
  simpa using h'

theorem components_reconstruct (T : TopCat.{0}) [Fintype (ZerothHomotopy T)] (a : H2p T 0) :
    (∑ i, componentCoordinate T i a • componentClass T i) = a := by
  classical
  apply componentCoordinates_injective T
  intro j
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single j]
  · rw [componentCoordinate_self, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [componentCoordinate_other T i j hij, smul_zero]
  · simp

def ComponentPointWitness (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) : Prop :=
  ∀ i : ZerothHomotopy (C.an V),
    ∃ x : V.X, ringKrullDim (V.X.presheaf.stalk x) = 0 ∧
      componentCoordinate (C.an V) i (C.cl V 0 (codimSingletonCycle V x 1)) ≠ 0 ∧
      ∀ j : ZerothHomotopy (C.an V), j ≠ i →
        componentCoordinate (C.an V) j (C.cl V 0 (codimSingletonCycle V x 1)) = 0

theorem componentClass_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (h : ComponentPointWitness C V)
    (i : ZerothHomotopy (C.an V)) :
    ∃ z ∈ CiclosCodim V.X 0, C.cl V 0 z = componentClass (C.an V) i := by
  obtain ⟨x,hx,hq,hcross⟩ := h i
  let q := componentCoordinate (C.an V) i (C.cl V 0 (codimSingletonCycle V x 1))
  have hq' : q ≠ 0 := hq
  refine ⟨q⁻¹ • codimSingletonCycle V x 1,
    (ciclosCodimSubmodule V.X 0).smul_mem _ (codimSingletonCycle_codim V 0 x hx 1), ?_⟩
  apply componentCoordinates_injective (C.an V)
  intro j
  rw [cl_rat_smul hC, map_smul]
  by_cases hij : i = j
  · subst j
    rw [componentCoordinate_self]
    change q⁻¹ * q = 1
    exact inv_mul_cancel₀ hq'
  · rw [hcross _ (Ne.symm hij), smul_zero, componentCoordinate_other _ _ _ hij]

theorem degree_zero_from_component_points {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) [Fintype (ZerothHomotopy (C.an V))]
    (h : ComponentPointWitness C V) (a : H2p (C.an V) 0) :
    ∃ z ∈ CiclosCodim V.X 0, C.cl V 0 z = a := by
  classical
  obtain ⟨z,hz,hcl⟩ :=
    sum_smul_algebraic hC V 0 Finset.univ
      (fun i => componentCoordinate (C.an V) i a)
      (componentClass (C.an V)) (fun i _ => componentClass_algebraic hC V h i)
  exact ⟨z,hz,hcl.trans (components_reconstruct (C.an V) a)⟩

#print axioms Hsing0ComponentsEquiv
#print axioms componentCoordinate
#print axioms componentClass
#print axioms componentCoordinate_self
#print axioms componentCoordinate_other
#print axioms componentCoordinates_injective
#print axioms components_reconstruct
#print axioms componentClass_algebraic
#print axioms degree_zero_from_component_points
end ATK.HodgeComponentsZero20261230
