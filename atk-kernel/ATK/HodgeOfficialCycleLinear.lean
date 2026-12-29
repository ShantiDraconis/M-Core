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
