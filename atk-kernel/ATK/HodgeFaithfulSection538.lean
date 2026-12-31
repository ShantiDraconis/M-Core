import ATK.HodgeOfficialCycleLinear
import ATK.Termos
namespace ATK.HodgeFaithfulSection538
open AlgebraicGeometry CategoryTheory ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open scoped BigOperators
noncomputable section

abbrev ActualCycles (W : VariedadeProjetivaLisa) (p : ℕ) :=
  ciclosCodimSubmodule W.X p
abbrev ActualHodgeClasses (C : ConstrucoesHodge) (W : VariedadeProjetivaLisa) (p : ℕ) :=
  ATK.L3Base.hodgeClasses (C.hodge W p)

/-- Correct direction of the historical section problem:
    actual rational codimension-p cycles to actual rational Hodge classes. -/
def nativeProjection {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p : ℕ) :
    ActualCycles W p →ₗ[ℚ] ActualHodgeClasses C W p :=
  LinearMap.codRestrict (ActualHodgeClasses C W p)
    ((clLinear hC W p).comp (ActualCycles W p).subtype)
    (fun z => hC.cl_hodge W p z z.property)

def SectionAt {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p : ℕ) : Prop :=
  ∃ s : ActualHodgeClasses C W p → ActualCycles W p,
    Function.RightInverse s (nativeProjection hC W p)

theorem projection_surj_iff {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p : ℕ) :
    Function.Surjective (nativeProjection hC W p) ↔
      ∀ a : H2p (C.an W) p, ATK.L3Base.IsHodgeClass (C.hodge W p) a →
        ∃ z ∈ CiclosCodim W.X p, C.cl W p z = a := by
  constructor
  · intro h a ha
    obtain ⟨z,hz⟩ := h ⟨a,ha⟩
    exact ⟨z.val,z.property,congrArg Subtype.val hz⟩
  · intro h a
    obtain ⟨z,hz,hcl⟩ := h a.val a.property
    exact ⟨⟨z,hz⟩,Subtype.ext hcl⟩

theorem section_iff_surj {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p : ℕ) :
    SectionAt hC W p ↔ Function.Surjective (nativeProjection hC W p) := by
  classical
  constructor
  · rintro ⟨s,hs⟩ a
    exact ⟨s a, hs a⟩
  · intro h
    exact ⟨fun a => Classical.choose (h a), fun a => Classical.choose_spec (h a)⟩

theorem section_iff_native {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p : ℕ) :
    SectionAt hC W p ↔
      ∀ a : H2p (C.an W) p, ATK.L3Base.IsHodgeClass (C.hodge W p) a →
        ∃ z ∈ CiclosCodim W.X p, C.cl W p z = a :=
  (section_iff_surj hC W p).trans (projection_surj_iff hC W p)

theorem sections_iff_original {C : ConstrucoesHodge} (hC : Coerente C) :
    (∀ W p, SectionAt hC W p) ↔ HodgeOficial C := by
  constructor
  · intro h W p
    exact (section_iff_native hC W p).mp (h W p)
  · intro h W p
    exact (section_iff_native hC W p).mpr (h W p)

theorem b5_iff_sections {C : ConstrucoesHodge} (hC : Coerente C) :
    ATK.Termos.Hodge.ponteB5 (modelo C) ↔
      ∀ W p, (p ≤ 1 ∨ W.n ≤ p + 1) → SectionAt hC W p := by
  constructor
  · intro h W p hp
    exact (section_iff_native hC W p).mpr (fun a ha => h W trivial p a hp ha)
  · intro h W _ p a hp ha
    exact (section_iff_native hC W p).mp (h W p hp) a ha

theorem o5_iff_sections {C : ConstrucoesHodge} (hC : Coerente C) :
    ATK.Termos.Hodge.produtorO5 (modelo C) ↔
      ∀ W p, 2 ≤ p → p + 2 ≤ W.n → SectionAt hC W p := by
  constructor
  · intro h W p hp hdim
    have hc := (ATK.Conditional.Hodge.middleClassical_iff (modelo C)).mp h
    exact (section_iff_native hC W p).mpr (fun a ha => hc W trivial p a hp hdim ha)
  · intro h
    apply (ATK.Conditional.Hodge.middleClassical_iff (modelo C)).mpr
    intro W _ p a hp hdim ha
    exact (section_iff_native hC W p).mp (h W p hp hdim) a ha

theorem original_consumer_sections {C : ConstrucoesHodge} (hC : Coerente C)
    (hb : ∀ W p, (p ≤ 1 ∨ W.n ≤ p + 1) → SectionAt hC W p)
    (ho : ∀ W p, 2 ≤ p → p + 2 ≤ W.n → SectionAt hC W p) :
    HodgeOficial C :=
  (hodgeOficial_iff_modelo C).mpr
    (ATK.Termos.Hodge.fecha ((b5_iff_sections hC).mpr hb) ((o5_iff_sections hC).mpr ho))

/-- Genuine cycle construction from the signed diagonal minors of the
    historical multiplicative divisor-product matrices. No geometric
    identification is assumed to follow from the arithmetic minors. -/
def diagonalSection {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p n : ℕ)
    (coord : ActualHodgeClasses C W p ≃ₗ[ℚ] (Fin n → ℚ))
    (z : Fin n → ActualCycles W p) (sign : Fin n → ℚ)
    (a : ActualHodgeClasses C W p) : ActualCycles W p :=
  ∑ i, (sign i * coord a i) • z i

theorem diagonalSection_rightInverse {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p n : ℕ)
    (coord : ActualHodgeClasses C W p ≃ₗ[ℚ] (Fin n → ℚ))
    (z : Fin n → ActualCycles W p) (sign : Fin n → ℚ)
    (hs : ∀ i, sign i * sign i = 1)
    (hdiag : ∀ i j, coord (nativeProjection hC W p (z i)) j =
      if j = i then sign i else 0) :
    Function.RightInverse (diagonalSection hC W p n coord z sign)
      (nativeProjection hC W p) := by
  classical
  intro a
  apply coord.injective
  funext j
  calc
    coord (nativeProjection hC W p (diagonalSection hC W p n coord z sign a)) j =
        ∑ i, (sign i * coord a i) * coord (nativeProjection hC W p (z i)) j := by
      simp [diagonalSection, map_sum, map_smul]
    _ = coord a j := by
      rw [Finset.sum_eq_single j]
      · rw [hdiag]
        simp only [if_pos rfl]
        calc
          sign j * coord a j * sign j = (sign j * sign j) * coord a j := by ring
          _ = coord a j := by rw [hs, one_mul]
      · intro i _ hij
        rw [hdiag, if_neg (Ne.symm hij), mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ j))

theorem native_diagonal_producer {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa) (p n : ℕ)
    (coord : ActualHodgeClasses C W p ≃ₗ[ℚ] (Fin n → ℚ))
    (z : Fin n → ActualCycles W p) (sign : Fin n → ℚ)
    (hs : ∀ i, sign i * sign i = 1)
    (hdiag : ∀ i j, coord (nativeProjection hC W p (z i)) j =
      if j = i then sign i else 0) :
    SectionAt hC W p :=
  ⟨diagonalSection hC W p n coord z sign,
    diagonalSection_rightInverse hC W p n coord z sign hs hdiag⟩

#print axioms nativeProjection
#print axioms projection_surj_iff
#print axioms section_iff_surj
#print axioms section_iff_native
#print axioms sections_iff_original
#print axioms b5_iff_sections
#print axioms o5_iff_sections
#print axioms original_consumer_sections
#print axioms diagonalSection
#print axioms diagonalSection_rightInverse
#print axioms native_diagonal_producer

end
end ATK.HodgeFaithfulSection538
