import ATK.HodgeFinitePointBasis20261231
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open AlgebraicGeometry ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeFinitePointBasis20261231
namespace ATK.HodgeDualResidual20261231
noncomputable section
set_option linter.all false

variable {C : ConstrucoesHodge} (hC : Coerente C)
variable (W : VariedadeProjetivaLisa) (p : ℕ)

abbrev NativeHodgeClass := ATK.L3Base.hodgeClasses (C.hodge W p)
abbrev Defect := NativeHodgeDefect hC W p

/-- The quotient characterization does not require finite dimension. -/
theorem defect_mk_zero_iff_native
    (a : NativeHodgeClass (C := C) W p) :
    (Submodule.Quotient.mk a : Defect hC W p) = 0 ↔
      (modelo C).IsAlgebraic (X := W) (p := p) a.1 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact (algebraic_iff_mem_cycleImage hC W p a.1).symm

/-- An exact rational cohomological test factors through the original
quotient by the actual cycle image. Every such test vanishes on that
image without requiring a geometric surjectivity hypothesis. -/
def defectTest (f : Module.Dual ℚ (Defect hC W p))
    (a : NativeHodgeClass (C := C) W p) : ℚ :=
  f (Submodule.Quotient.mk a)

theorem defectTest_algebraic_zero (f : Module.Dual ℚ (Defect hC W p))
    (a : NativeHodgeClass (C := C) W p)
    (ha : (modelo C).IsAlgebraic (X := W) (p := p) a.1) :
    defectTest hC W p f a = 0 := by
  unfold defectTest
  rw [(defect_mk_zero_iff_native hC W p a).mpr ha, map_zero]

/-- A normalized dual test equals one precisely when the particular native
class is NOT in the cycle image. This converts a genuine residual into an
exact refutation witness, not a numerical approximation or synthetic space. -/
theorem native_nonAlgebraic_iff_normalized_defectTest
    (a : NativeHodgeClass (C := C) W p) :
    ¬ (modelo C).IsAlgebraic (X := W) (p := p) a.1 ↔
      ∃ f : Module.Dual ℚ (Defect hC W p), defectTest hC W p f a = 1 := by
  constructor
  · intro h
    have hn : (Submodule.Quotient.mk a : Defect hC W p) ≠ 0 :=
      fun he => h ((defect_mk_zero_iff_native hC W p a).mp he)
    exact Module.Projective.exists_dual_eq_one ℚ hn
  · rintro ⟨f,hf⟩ ha
    exact zero_ne_one ((defectTest_algebraic_zero hC W p f a ha).symm.trans hf)

theorem native_algebraic_iff_all_defectTests_zero
    (a : NativeHodgeClass (C := C) W p) :
    (modelo C).IsAlgebraic (X := W) (p := p) a.1 ↔
      ∀ f : Module.Dual ℚ (Defect hC W p), defectTest hC W p f a = 0 := by
  constructor
  · intro ha f
    exact defectTest_algebraic_zero hC W p f a ha
  · intro h
    by_contra hn
    obtain ⟨f,hf⟩ := (native_nonAlgebraic_iff_normalized_defectTest hC W p a).mp hn
    exact zero_ne_one ((h f).symm.trans hf)

variable [FiniteDimensional ℚ (NativeHodgeClass (C := C) W p)]

/-- A finite vector of exact rational coordinates of the genuine defect, using
a basis of the quotient, not an artificial vector of candidate Hodge values. -/
def defectVector (a : NativeHodgeClass (C := C) W p) :
    Fin (Module.finrank ℚ (Defect hC W p)) → ℚ :=
  (Module.finBasis ℚ (Defect hC W p)).equivFun (Submodule.Quotient.mk a)

theorem defectVector_zero_iff_native
    (a : NativeHodgeClass (C := C) W p) :
    defectVector hC W p a = 0 ↔
      (modelo C).IsAlgebraic (X := W) (p := p) a.1 := by
  unfold defectVector
  rw [← (Module.finBasis ℚ (Defect hC W p)).equivFun.map_zero]
  rw [(Module.finBasis ℚ (Defect hC W p)).equivFun.injective.eq_iff]
  exact defect_mk_zero_iff_native hC W p a

theorem defectVector_sub
    (a b : NativeHodgeClass (C := C) W p) :
    defectVector hC W p (a-b) = defectVector hC W p a - defectVector hC W p b := by
  change ((Module.finBasis ℚ (Defect hC W p)).equivFun
    ((algebraicInsideHodge hC W p).mkQ (a-b))) = _
  rw [map_sub,map_sub]
  rfl

/-- Exact equality of residual vectors is equivalent to producing a genuine
cycle for the difference of the two original native Hodge classes. -/
theorem defectVector_eq_iff_difference
    (a b : NativeHodgeClass (C := C) W p) :
    defectVector hC W p a = defectVector hC W p b ↔
      (modelo C).IsAlgebraic (X := W) (p := p) (a.1-b.1) := by
  rw [← sub_eq_zero,← defectVector_sub]
  exact defectVector_zero_iff_native hC W p (a-b)

theorem defectVector_length_exact :
    Module.finrank ℚ (Defect hC W p) =
      Module.finrank ℚ (NativeHodgeClass (C := C) W p) -
        Module.finrank ℚ (cycleImage hC W p) :=
  nativeHodgeDefect_rank_exact hC W p

/-- An independently established vanishing of every coordinate produces
the original native cycle witness. The proof explicitly recovers the
actual finite point-basis combination rather than using a boolean flag. -/
theorem native_cycle_of_defectVector_zero
    (a : NativeHodgeClass (C := C) W p)
    (h : ∀ j, defectVector hC W p a j = 0) :
    ∃ (B : FinitePointBasis hC W p) (c : Fin B.count → ℚ),
      pointBasisCycle hC W p B c ∈ CiclosCodim W.X p ∧
        C.cl W p (pointBasisCycle hC W p B c) = a.1 := by
  have hf : defectVector hC W p a = 0 := funext h
  have ha := (defectVector_zero_iff_native hC W p a).mp hf
  have hm := (algebraic_iff_mem_cycleImage hC W p a.1).mp ha
  obtain ⟨B⟩ := finitePointBasis_exists hC W p
  obtain ⟨c,hc,hcl⟩ := pointBasisCycle_surjective_image hC W p B a.1 hm
  exact ⟨B,c,hc,hcl⟩

#print axioms defect_mk_zero_iff_native
#print axioms defectTest
#print axioms defectTest_algebraic_zero
#print axioms native_nonAlgebraic_iff_normalized_defectTest
#print axioms native_algebraic_iff_all_defectTests_zero
#print axioms defectVector
#print axioms defectVector_zero_iff_native
#print axioms defectVector_sub
#print axioms defectVector_eq_iff_difference
#print axioms defectVector_length_exact
#print axioms native_cycle_of_defectVector_zero
end
end ATK.HodgeDualResidual20261231
