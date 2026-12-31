import ATK.BSDShaArithmeticIndex20261231
import ATK.BSDShaFiniteLayerSplittingField20261231

/-! Arithmetic monotonicity of the original Sha period-index invariants.
No norm on synthetic classes: all splitting degrees refer to actual
Galois relative coboundaries. -/
namespace ATK.BSDShaSplittingDegreeArithmetic
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaMinimumSplittingDegree ATK.BSDShaArithmeticIndex

theorem realized_of_zsmul (E : WeierstrassCurve ℚ) (a : sha E) (k : ℤ)
    (d : ℕ) (hd : DegreeRealized E a d) :
    DegreeRealized E (k • a) d := by
  obtain ⟨L,f,Q,hL,hd,hf,hQ⟩ := hd
  refine ⟨L,k • f,k • Q,hL,hd,?_,?_⟩
  · rw [map_zsmul,hf]
    rfl
  · intro σ hσ
    change k • (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      acao E σ (k • Q) - k • Q
    rw [hQ σ hσ,map_zsmul,zsmul_sub]

theorem minDegree_zsmul_le (E : WeierstrassCurve ℚ) (a : sha E) (k : ℤ) :
    minDegree E (k • a) ≤ minDegree E a :=
  minDegree_le E (k • a) (realized_of_zsmul E a k _ (minDegree_realized E a))

theorem index_zsmul_dvd (E : WeierstrassCurve ℚ) (a : sha E) (k : ℤ) :
    arithmeticIndex E (k • a) ∣ arithmeticIndex E a :=
  common_dvd_index E a _ fun d hd =>
    index_is_common E (k • a) d (realized_of_zsmul E a k d hd)

/-- Every generator of the same actual cyclic subgroup has the same exact
set of splitting degrees, minimum and arithmetic index. -/
theorem cyclic_generator_invariance (E : WeierstrassCurve ℚ) (a b : sha E)
    (hab : ∃ k : ℤ, b = k • a) (hba : ∃ l : ℤ, a = l • b) :
    (∀ d, DegreeRealized E a d ↔ DegreeRealized E b d) ∧
    minDegree E a = minDegree E b ∧ arithmeticIndex E a = arithmeticIndex E b := by
  obtain ⟨k,hk⟩ := hab
  obtain ⟨l,hl⟩ := hba
  have h (d : ℕ) : DegreeRealized E a d ↔ DegreeRealized E b d :=
    ⟨fun hd => by rw [hk]; exact realized_of_zsmul E a k d hd,
     fun hd => by rw [hl]; exact realized_of_zsmul E b l d hd⟩
  refine ⟨h,le_antisymm (minDegree_le E a ((h _).mpr (minDegree_realized E b)))
    (minDegree_le E b ((h _).mp (minDegree_realized E a))),?_⟩
  exact Nat.dvd_antisymm
    (common_dvd_index E b _ fun d hd => index_is_common E a d ((h _).mpr hd))
    (common_dvd_index E a _ fun d hd => index_is_common E b d ((h _).mp hd))

/-- Submultiplicativity of the minimum splitting degree under addition:
take the actual compositum of two minimum fields, and add relative
coboundaries over its fixing subgroup. -/
theorem minDegree_add_le_mul (E : WeierstrassCurve ℚ) (a b : sha E) :
    minDegree E (a+b) ≤ minDegree E a * minDegree E b := by
  obtain ⟨F,f,Q,hF,hFa,hfa,hQ⟩ := minDegree_realized E a
  obtain ⟨G,g,R,hG,hGb,hgb,hR⟩ := minDegree_realized E b
  letI : FiniteDimensional ℚ F := hF
  letI : FiniteDimensional ℚ G := hG
  let L := F ⊔ G
  letI : FiniteDimensional ℚ L := inferInstance
  have hs : DegreeRealized E (a+b) (Module.finrank ℚ L) := by
    refine ⟨L,f+g,Q+R,inferInstance,rfl,?_,?_⟩
    · rw [map_add,hfa,hgb]
      rfl
    · intro σ hσ
      change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ +
        (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ (Q+R) - (Q+R)
      rw [hQ σ (IntermediateField.fixingSubgroup_le (show F ≤ L from le_sup_left) hσ),
        hR σ (IntermediateField.fixingSubgroup_le (show G ≤ L from le_sup_right) hσ),map_add]
      abel
  calc
    _ ≤ Module.finrank ℚ L := minDegree_le E (a+b) hs
    _ ≤ Module.finrank ℚ F * Module.finrank ℚ G := IntermediateField.finrank_sup_le F G
    _ = _ := by rw [hFa,hGb]

set_option pp.fullNames true
#print axioms realized_of_zsmul
#print axioms minDegree_zsmul_le
#print axioms index_zsmul_dvd
#print axioms cyclic_generator_invariance
#print axioms minDegree_add_le_mul
end ATK.BSDShaSplittingDegreeArithmetic
