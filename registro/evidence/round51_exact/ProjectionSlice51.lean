import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

namespace LRE

/-! ## 1. Basic Structure -/

/-- A projection-lifting system consists of:
    - A continuous domain C (abelian group)
    - A discrete domain D (abelian group)  
    - A projection π: C → D (surjective homomorphism)
    - A lifting ι: D → C (section)
-/
structure ProjectionSystem (C D : Type*) [AddCommGroup C] [AddCommGroup D] where
  π : C →+ D  -- projection (group homomorphism)
  ι : D → C   -- lifting (set-theoretic map)
  π_surj : Function.Surjective π
  section_property : ∀ d : D, π (ι d) = d  -- π ∘ ι = id_D

namespace ProjectionSystem

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]
variable (sys : ProjectionSystem C D)

/-! ## 2. Derived Operators -/

/-- The closure operator: C ↦ ι(π(x))
    Returns the "canonical representative" of x after projection -/
def closure (x : C) : C :=
  sys.ι (sys.π x)

notation:max "𝒞" => closure

/-- The residue operator: R(x) = x - 𝒞(x)
    Measures "what is lost" in the projection-lifting cycle -/
def residue (x : C) : C :=
  x - sys.closure x

notation:max "R" => residue

/-! ## 3. Basic Properties -/

/-- Closure is idempotent: 𝒞(𝒞(x)) = 𝒞(x) -/
theorem closure_idempotent (x : C) :
  sys.closure (sys.closure x) = sys.closure x := by
  unfold closure
  simp [sys.section_property]

/-- Residue vanishes on the image of ι -/
theorem residue_zero_on_image (d : D) :
  sys.residue (sys.ι d) = 0 := by
  unfold residue closure
  simp [sys.section_property]

/-- Residue lies in the kernel of π -/
theorem residue_in_kernel (x : C) :
  sys.π (sys.residue x) = 0 := by
  unfold residue
  simp [AddMonoidHom.map_sub]
  unfold closure
  simp [sys.section_property]

/-! ## 4. Main Theorem: Inevitability of Residue -/

/-- The kernel of the projection -/
def kernel : AddSubgroup C :=
  AddMonoidHom.ker sys.π

/-- Main Theorem (LRE Part 1): 
    Residue is identically zero iff π is injective iff kernel is trivial -/
theorem residue_zero_iff_injective :
  (∀ x : C, sys.residue x = 0) ↔ Function.Injective sys.π := by
  constructor
  · -- Forward direction: All residues zero → π injective
    intro h_all_zero x y h_eq
    have hx := h_all_zero x
    have hy := h_all_zero y
    unfold residue closure at hx hy
    rw [sub_eq_zero] at hx hy
    exact hx.trans ((congrArg sys.ι h_eq).trans hy.symm)
  · -- Reverse direction: π injective → all residues zero
    intro h_inj x
    unfold residue closure
    apply sub_eq_zero.mpr
    apply h_inj
    simp [sys.section_property]

/-- Main Theorem (LRE Part 2):
    If kernel is non-trivial, then residue exists -/
theorem residue_exists_of_nontrivial_kernel
  (h_nontrivial : ∃ h : C, h ≠ 0 ∧ sys.π h = 0) :
  ∃ x : C, sys.residue x ≠ 0 := by
  obtain ⟨h, h_ne_zero, h_in_ker⟩ := h_nontrivial
  refine ⟨h + sys.ι 0, ?_⟩
  unfold residue closure
  rw [map_add, h_in_ker, sys.section_property, zero_add, add_sub_cancel_right]
  exact h_ne_zero

/-! ## 5. Residue Characterization -/

/-- Residue is zero iff x is in the image of ι -/
theorem residue_zero_iff_in_image (x : C) :
  sys.residue x = 0 ↔ ∃ d : D, sys.ι d = x := by
  constructor
  · intro h
    use sys.π x
    unfold residue at h
    rw [sub_eq_zero] at h
    exact h.symm
  · intro ⟨d, hd⟩
    rw [← hd]
    exact sys.residue_zero_on_image d

/-- The set of residue-free points is exactly the image of ι -/
def residueFreeSubspace : Set C :=
  {x : C | sys.residue x = 0}

theorem residueFree_eq_image :
  sys.residueFreeSubspace = Set.range sys.ι := by
  ext x
  simp [residueFreeSubspace]
  exact sys.residue_zero_iff_in_image x

/-! ## 6. Additivity (when ι is a homomorphism) -/

/-- If ι is also a group homomorphism, residue is additive -/
theorem residue_additive
  (h_ι_add : ∀ d₁ d₂ : D, sys.ι (d₁ + d₂) = sys.ι d₁ + sys.ι d₂)
  (x y : C) :
  sys.residue (x + y) = sys.residue x + sys.residue y := by
  unfold residue closure
  simp [AddMonoidHom.map_add]
  rw [h_ι_add]
  abel


end ProjectionSystem
end LRE

namespace LRE.ProjectionSystem
variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]
variable (sys : ProjectionSystem C D)

/-- Exact set-level decomposition; no additivity of the section needed. -/
def splitEquiv : C ≃ D × sys.π.ker where
  toFun x := (sys.π x, ⟨sys.residue x, sys.residue_in_kernel x⟩)
  invFun z := sys.ι z.1 + z.2.1
  left_inv x := by
    simp only [residue, closure]
    abel
  right_inv := by
    rintro ⟨d,k⟩
    have hk : sys.π (k : C) = 0 := k.property
    have h : sys.π (sys.ι d + (k : C)) = d := by
      rw [map_add, sys.section_property, hk, add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change sys.residue (sys.ι d + (k : C)) = (k : C)
      unfold residue closure
      rw [h]
      abel

theorem section_additive_iff_residue_additive :
    (∀ d₁ d₂, sys.ι (d₁+d₂) = sys.ι d₁ + sys.ι d₂) ↔
      (∀ x y, sys.residue (x+y) = sys.residue x + sys.residue y) := by
  constructor
  · exact sys.residue_additive
  · intro h d₁ d₂
    have he := h (sys.ι d₁) (sys.ι d₂)
    rw [sys.residue_zero_on_image, sys.residue_zero_on_image, zero_add] at he
    unfold residue closure at he
    rw [map_add, sys.section_property, sys.section_property] at he
    exact (sub_eq_zero.mp he).symm

theorem kernel_nontrivial_iff_residue_nonzero :
    (∃ h : C, h ≠ 0 ∧ sys.π h = 0) ↔ ∃ x : C, sys.residue x ≠ 0 := by
  constructor
  · exact sys.residue_exists_of_nontrivial_kernel
  · rintro ⟨x,hx⟩
    exact ⟨sys.residue x,hx,sys.residue_in_kernel x⟩

end LRE.ProjectionSystem
#print axioms LRE.ProjectionSystem.residue_exists_of_nontrivial_kernel
#print axioms LRE.ProjectionSystem.residue_additive
#print axioms LRE.ProjectionSystem.splitEquiv
#print axioms LRE.ProjectionSystem.section_additive_iff_residue_additive
#print axioms LRE.ProjectionSystem.kernel_nontrivial_iff_residue_nonzero

namespace LRE.ProjectionSystem
variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]
variable (sys : ProjectionSystem C D)

def splitAddEquiv (h : ∀ d₁ d₂, sys.ι (d₁+d₂) = sys.ι d₁ + sys.ι d₂) :
    C ≃+ D × sys.π.ker :=
  { sys.splitEquiv with
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add _ _ _
      · apply Subtype.ext
        exact sys.residue_additive h x y }

def productSystem : ProjectionSystem (ℤ × ℤ) ℤ where
  π := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
  ι := fun d => (d,0)
  π_surj := fun d => ⟨(d,0),rfl⟩
  section_property := fun _ => rfl

theorem product_kernel : ∃ h : ℤ × ℤ, h ≠ 0 ∧ productSystem.π h = 0 :=
  ⟨(0,1),by decide,rfl⟩

theorem product_section_additive : ∀ d₁ d₂, productSystem.ι (d₁+d₂) =
    productSystem.ι d₁ + productSystem.ι d₂ := by
  intro d₁ d₂
  rfl

theorem product_consumer : ∃ x : ℤ × ℤ, productSystem.residue x ≠ 0 :=
  productSystem.residue_exists_of_nontrivial_kernel product_kernel

def nonlinearSystem : ProjectionSystem (ℤ × ℤ) ℤ :=
  { productSystem with ι := fun d => (d,d*d), section_property := fun _ => rfl }

theorem nonlinear_section_not_additive :
    ¬ ∀ d₁ d₂, nonlinearSystem.ι (d₁+d₂) = nonlinearSystem.ι d₁ + nonlinearSystem.ι d₂ := by
  intro h
  have hh := h 1 1
  have h2 : ((2,4) : ℤ × ℤ) ≠ (2,2) := by decide
  exact h2 hh

theorem nonlinear_residue_not_additive :
    ¬ ∀ x y, nonlinearSystem.residue (x+y) =
      nonlinearSystem.residue x + nonlinearSystem.residue y :=
  fun h => nonlinear_section_not_additive
    ((nonlinearSystem.section_additive_iff_residue_additive).mpr h)

end LRE.ProjectionSystem
#print axioms LRE.ProjectionSystem.splitAddEquiv
#print axioms LRE.ProjectionSystem.product_kernel
#print axioms LRE.ProjectionSystem.product_section_additive
#print axioms LRE.ProjectionSystem.product_consumer
#print axioms LRE.ProjectionSystem.nonlinear_section_not_additive
#print axioms LRE.ProjectionSystem.nonlinear_residue_not_additive
