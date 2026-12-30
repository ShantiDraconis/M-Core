import ATK.HodgeOficial
import Mathlib.Algebra.Module.LinearMap.Rat

open AlgebraicGeometry CategoryTheory ATK.HodgeOficial

namespace ATK.HodgeOfficialCycleLinear

universe u

/-- Pointwise scalar multiplication preserves locally finite support by
mapRange and its support-subset theorem. Mathlib has only the additive cycle
group at this pin; this supplies its actual rational vector-space structure. -/
instance cycleRatSMul (X : Type u) [TopologicalSpace X] :
    SMul ℚ (Function.locallyFinsupp X ℚ) where
  smul a z := z.mapRange (fun q => a • q) (smul_zero a)

def cycleCoeAddHom (X : Type u) [TopologicalSpace X] :
    Function.locallyFinsupp X ℚ →+ (X → ℚ) where
  toFun z := z
  map_zero' := rfl
  map_add' _ _ := rfl

instance cycleRatModule (X : Type u) [TopologicalSpace X] :
    Module ℚ (Function.locallyFinsupp X ℚ) :=
  Function.Injective.module ℚ (cycleCoeAddHom X)
    Function.locallyFinsuppWithin.coe_injective (fun _ _ => rfl)

/-- Actual codimension-p algebraic cycles (locally finite rational support)
form a rational submodule, with the official codimension predicate unchanged. -/
def ciclosCodimSubmodule (X : Scheme) (p : ℕ) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier := CiclosCodim X p
  zero_mem' := zero_mem_ciclosCodim X p
  add_mem' := by
    intro a b ha hb x hx
    by_cases hax : a x = 0
    · apply hb x
      intro hbx
      apply hx
      change a x + b x = 0
      simp [hax,hbx]
    · exact ha x hax
  smul_mem' := by
    intro a z hz x hx
    apply hz x
    intro h0
    apply hx
    change a • z x = 0
    simp [h0]

theorem cl_zero {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) : C.cl V p 0 = 0 := by
  have h := hC.cl_add V p 0 0
  rw [zero_add] at h
  exact add_left_cancel (show C.cl V p 0 + C.cl V p 0 = C.cl V p 0 + 0 by
    simpa only [add_zero] using h.symm)

/-- No separate scalar-linearity axiom is needed: both actual carriers are
ℚ-modules, so the additive cycle-class map is automatically ℚ-linear. -/
noncomputable def clLinear {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    AlgebraicCycle V.X ℚ →ₗ[ℚ] H2p (C.an V) p :=
  AddMonoidHom.toRatLinearMap
    { toFun := C.cl V p
      map_zero' := cl_zero hC V p
      map_add' := hC.cl_add V p }

theorem cl_rat_smul {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : ℚ)
    (z : AlgebraicCycle V.X ℚ) :
    C.cl V p (a • z) = a • C.cl V p z :=
  (clLinear hC V p).map_smul a z

/-- The exact official zero-class obligation is inhabited by the actual zero cycle. -/
theorem zero_class_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = (0 : H2p (C.an V) p) :=
  ⟨0, zero_mem_ciclosCodim V.X p, cl_zero hC V p⟩

theorem zero_class_model_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    (modelo C).IsAlgebraic (X := V) (p := p) (0 : H2p (C.an V) p) :=
  zero_class_algebraic hC V p

/-- The genuine cycle-class image is a rational submodule of singular cohomology. -/
noncomputable def cycleImage {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    Submodule ℚ (H2p (C.an V) p) :=
  (ciclosCodimSubmodule V.X p).map (clLinear hC V p)

theorem algebraic_iff_mem_cycleImage {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (α : H2p (C.an V) p) :
    (∃ z ∈ CiclosCodim V.X p, C.cl V p z = α) ↔ α ∈ cycleImage hC V p := by
  rw [cycleImage, Submodule.mem_map]
  rfl

theorem cycleImage_le_hodgeClasses {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    cycleImage hC V p ≤ ATK.L3Base.hodgeClasses (C.hodge V p) := by
  intro α hα
  obtain ⟨z,hz,rfl⟩ := (algebraic_iff_mem_cycleImage hC V p α).mpr hα
  exact hC.cl_hodge V p z hz

/-- Any finite rational combination of already represented classes has a
genuine codimension-p cycle representative, with no new geometry hypothesis. -/
theorem sum_smul_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) {ι : Type*} (s : Finset ι)
    (a : ι → ℚ) (α : ι → H2p (C.an V) p)
    (h : ∀ i ∈ s, ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α i) :
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = ∑ i ∈ s, a i • α i := by
  apply (algebraic_iff_mem_cycleImage hC V p _).mpr
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact (algebraic_iff_mem_cycleImage hC V p _).mp (h i hi)

/-- If an actual cohomology degree vanishes, all its Hodge classes have
the zero cycle witness. This theorem does not assume any global vanishing. -/
theorem vanishing_degree_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) [Subsingleton (H2p (C.an V) p)]
    (α : H2p (C.an V) p) :
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  rw [Subsingleton.elim α 0]
  exact zero_class_algebraic hC V p

end ATK.HodgeOfficialCycleLinear

#print axioms ATK.HodgeOfficialCycleLinear.cl_zero
#print axioms ATK.HodgeOfficialCycleLinear.cl_rat_smul
#print axioms ATK.HodgeOfficialCycleLinear.zero_class_algebraic
#print axioms ATK.HodgeOfficialCycleLinear.zero_class_model_algebraic
#print axioms ATK.HodgeOfficialCycleLinear.algebraic_iff_mem_cycleImage
#print axioms ATK.HodgeOfficialCycleLinear.cycleImage_le_hodgeClasses
#print axioms ATK.HodgeOfficialCycleLinear.sum_smul_algebraic
#print axioms ATK.HodgeOfficialCycleLinear.vanishing_degree_algebraic

#print axioms ATK.HodgeOfficialCycleLinear.cycleRatModule

open scoped Classical BigOperators
namespace ATK.HodgeOfficialCycleLinear

theorem singleton_scaled (V : VariedadeProjetivaLisa) (x : V.X) (q : ℚ) :
    codimSingletonCycle V x q = q • codimSingletonCycle V x 1 := by
  classical
  ext y
  change codimSingletonCycle V x q y = q • codimSingletonCycle V x 1 y
  simp only [codimSingletonCycle_apply]
  split_ifs <;> simp

/-- Exact finite expansion in actual cycles; every rational coefficient,
including its sign, is the original cycle coordinate. -/
theorem cycle_expansion (V : VariedadeProjetivaLisa)
    (z : AlgebraicCycle V.X ℚ) :
    z = ∑ x ∈ (cycle_support_finite V z).toFinset, z x • codimSingletonCycle V x 1 := by
  conv_lhs => rw [← cycle_finite_decomposition V z]
  apply Finset.sum_congr rfl
  intro x _
  exact singleton_scaled V x _

/-- The actual codimension submodule is generated by exactly the scheme
points of that codimension, no extra spanning or finiteness hypothesis. -/
theorem codim_eq_point_span (V : VariedadeProjetivaLisa) (p : ℕ) :
    ciclosCodimSubmodule V.X p =
      Submodule.span ℚ {z | ∃ x : V.X, ringKrullDim (V.X.presheaf.stalk x) = p ∧
        codimSingletonCycle V x 1 = z} := by
  classical
  apply le_antisymm
  · intro z hz
    change z ∈ CiclosCodim V.X p at hz
    rw [cycle_expansion V z]
    apply Submodule.sum_mem
    intro x hx
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have hmem : x ∈ z.support := by simpa using hx
    exact ⟨x, hz x hmem, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact codimSingletonCycle_codim V p x hx 1

/-- Point classes in the exact official singular cohomology type. -/
def pointClassSet (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) (p : ℕ) :
    Set (H2p (C.an V) p) :=
  {a | ∃ x : V.X, ringKrullDim (V.X.presheaf.stalk x) = p ∧
    C.cl V p (codimSingletonCycle V x 1) = a}

theorem cycleImage_eq_pointSpan {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) :
    cycleImage hC V p = Submodule.span ℚ (pointClassSet C V p) := by
  rw [cycleImage, codim_eq_point_span, Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨codimSingletonCycle V x 1, ⟨x,hx,rfl⟩,rfl⟩

theorem cycleClass_finite_sum {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (z : AlgebraicCycle V.X ℚ) :
    C.cl V p z =
      ∑ x ∈ (cycle_support_finite V z).toFinset,
        z x • C.cl V p (codimSingletonCycle V x 1) := by
  change clLinear hC V p z = _
  conv_lhs => rw [cycle_expansion V z]
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- Normalizing the genuine point classes gives uniqueness of the
cycle-class map on the full original codimension submodule. -/
theorem cl_eq_on_codim_of_points (V : VariedadeProjetivaLisa) (p : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (f g : AlgebraicCycle V.X ℚ →ₗ[ℚ] W)
    (h : ∀ x : V.X, ringKrullDim (V.X.presheaf.stalk x) = p →
      f (codimSingletonCycle V x 1) = g (codimSingletonCycle V x 1))
    (z : AlgebraicCycle V.X ℚ) (hz : z ∈ CiclosCodim V.X p) : f z = g z := by
  classical
  conv_lhs => rw [cycle_expansion V z]
  conv_rhs => rw [cycle_expansion V z]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro x hx
  have hm : x ∈ z.support := by simpa using hx
  rw [h x (hz x hm)]

theorem hodge_iff_pointSpan {C : ConstrucoesHodge} (hC : Coerente C) :
    HodgeOficial C ↔ ∀ V p,
      Submodule.span ℚ (pointClassSet C V p) = ATK.L3Base.hodgeClasses (C.hodge V p) := by
  constructor
  · intro h V p
    rw [← cycleImage_eq_pointSpan hC]
    apply le_antisymm (cycleImage_le_hodgeClasses hC V p)
    intro a ha
    exact (algebraic_iff_mem_cycleImage hC V p a).mp (h V p a ha)
  · intro h V p a ha
    apply (algebraic_iff_mem_cycleImage hC V p a).mpr
    rw [cycleImage_eq_pointSpan, h V p]
    exact ha

/-- The precise algebraic residue in the original cohomology space. -/
abbrev PointResidual (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) (p : ℕ) :=
  H2p (C.an V) p ⧸ Submodule.span ℚ (pointClassSet C V p)

theorem pointResidual_eq_zero_iff {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : H2p (C.an V) p) :
    (Submodule.Quotient.mk a : PointResidual C V p) = 0 ↔
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = a := by
  rw [Submodule.Quotient.mk_eq_zero, ← cycleImage_eq_pointSpan hC]
  exact (algebraic_iff_mem_cycleImage hC V p a).symm

/-- Distinct cohomology classes can have the same residue precisely when
their difference is a genuine algebraic cycle class. -/
theorem pointResidual_eq_iff_difference {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a b : H2p (C.an V) p) :
    (Submodule.Quotient.mk a : PointResidual C V p) = Submodule.Quotient.mk b ↔
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = a-b := by
  rw [← pointResidual_eq_zero_iff hC V p (a-b)]
  change _ ↔ (Submodule.Quotient.mk (a-b) : PointResidual C V p) = 0
  change _ ↔ (Submodule.mkQ _ (a-b) : PointResidual C V p) = 0
  rw [map_sub, sub_eq_zero]
  rfl

end ATK.HodgeOfficialCycleLinear

#print axioms ATK.HodgeOfficialCycleLinear.singleton_scaled
#print axioms ATK.HodgeOfficialCycleLinear.cycle_expansion
#print axioms ATK.HodgeOfficialCycleLinear.codim_eq_point_span
#print axioms ATK.HodgeOfficialCycleLinear.cycleImage_eq_pointSpan
#print axioms ATK.HodgeOfficialCycleLinear.cycleClass_finite_sum
#print axioms ATK.HodgeOfficialCycleLinear.cl_eq_on_codim_of_points
#print axioms ATK.HodgeOfficialCycleLinear.hodge_iff_pointSpan
#print axioms ATK.HodgeOfficialCycleLinear.pointResidual_eq_zero_iff
#print axioms ATK.HodgeOfficialCycleLinear.pointResidual_eq_iff_difference
