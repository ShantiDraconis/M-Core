import HodgeMonodromyTransport539
namespace ATK.HodgeGeometricCorrespondence540
open ATK.HodgeOficial ATK.HodgeFaithfulSection538
open scoped BigOperators
noncomputable section

/-- Exact push-pull transport of a genuine native cycle section along a finite
    correspondence. The geometric degree identity and the genuine cycle class
    square remain independently required, not consequences of this definition. -/
def degreeDescendedSection {C : ConstrucoesHodge} (hC : Coerente C)
    (Y X : VariedadeProjetivaLisa) (p : ℕ) (d : ℚ)
    (pullH : ActualHodgeClasses C X p →ₗ[ℚ] ActualHodgeClasses C Y p)
    (pushZ : ActualCycles Y p →ₗ[ℚ] ActualCycles X p)
    (s : ActualHodgeClasses C Y p → ActualCycles Y p) :
    ActualHodgeClasses C X p → ActualCycles X p :=
  fun a => d⁻¹ • pushZ (s (pullH a))

theorem degreeDescended_rightInverse {C : ConstrucoesHodge} (hC : Coerente C)
    (Y X : VariedadeProjetivaLisa) (p : ℕ) (d : ℚ) (hd : d ≠ 0)
    (pullH : ActualHodgeClasses C X p →ₗ[ℚ] ActualHodgeClasses C Y p)
    (pushH : ActualHodgeClasses C Y p →ₗ[ℚ] ActualHodgeClasses C X p)
    (pushZ : ActualCycles Y p →ₗ[ℚ] ActualCycles X p)
    (hcomm : ∀ z, nativeProjection hC X p (pushZ z) =
      pushH (nativeProjection hC Y p z))
    (hdeg : ∀ a, pushH (pullH a) = d • a)
    (s : ActualHodgeClasses C Y p → ActualCycles Y p)
    (hs : Function.RightInverse s (nativeProjection hC Y p)) :
    Function.RightInverse (degreeDescendedSection hC Y X p d pullH pushZ s)
      (nativeProjection hC X p) := by
  intro a
  change nativeProjection hC X p (d⁻¹ • pushZ (s (pullH a))) = a
  rw [map_smul, hcomm, hs (pullH a), hdeg, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem finiteDegree_section {C : ConstrucoesHodge} (hC : Coerente C)
    (Y X : VariedadeProjetivaLisa) (p : ℕ) (d : ℚ) (hd : d ≠ 0)
    (pullH : ActualHodgeClasses C X p →ₗ[ℚ] ActualHodgeClasses C Y p)
    (pushH : ActualHodgeClasses C Y p →ₗ[ℚ] ActualHodgeClasses C X p)
    (pushZ : ActualCycles Y p →ₗ[ℚ] ActualCycles X p)
    (hcomm : ∀ z, nativeProjection hC X p (pushZ z) =
      pushH (nativeProjection hC Y p z))
    (hdeg : ∀ a, pushH (pullH a) = d • a)
    (hs : SectionAt hC Y p) : SectionAt hC X p := by
  obtain ⟨s,hs⟩ := hs
  exact ⟨degreeDescendedSection hC Y X p d pullH pushZ s,
    degreeDescended_rightInverse hC Y X p d hd pullH pushH pushZ hcomm hdeg s hs⟩

/-- Codimension-two blow-up formula with its actual exceptional cycle map.
    This is the precise section construction used by Hilbert squares. -/
def blowupSection {C : ConstrucoesHodge} (hC : Coerente C)
    (A T B : VariedadeProjetivaLisa) (p q : ℕ)
    (split : ActualHodgeClasses C B p ≃ₗ[ℚ]
      (ActualHodgeClasses C A p × ActualHodgeClasses C T q))
    (bZ : ActualCycles A p →ₗ[ℚ] ActualCycles B p)
    (eZ : ActualCycles T q →ₗ[ℚ] ActualCycles B p)
    (sA : ActualHodgeClasses C A p → ActualCycles A p)
    (sT : ActualHodgeClasses C T q → ActualCycles T q) :
    ActualHodgeClasses C B p → ActualCycles B p :=
  fun a => bZ (sA (split a).1) + eZ (sT (split a).2)

theorem blowupSection_rightInverse {C : ConstrucoesHodge} (hC : Coerente C)
    (A T B : VariedadeProjetivaLisa) (p q : ℕ)
    (split : ActualHodgeClasses C B p ≃ₗ[ℚ]
      (ActualHodgeClasses C A p × ActualHodgeClasses C T q))
    (bZ : ActualCycles A p →ₗ[ℚ] ActualCycles B p)
    (eZ : ActualCycles T q →ₗ[ℚ] ActualCycles B p)
    (hb : ∀ z, split (nativeProjection hC B p (bZ z)) =
      (nativeProjection hC A p z, 0))
    (he : ∀ z, split (nativeProjection hC B p (eZ z)) =
      (0, nativeProjection hC T q z))
    (sA : ActualHodgeClasses C A p → ActualCycles A p)
    (sT : ActualHodgeClasses C T q → ActualCycles T q)
    (hsA : Function.RightInverse sA (nativeProjection hC A p))
    (hsT : Function.RightInverse sT (nativeProjection hC T q)) :
    Function.RightInverse (blowupSection hC A T B p q split bZ eZ sA sT)
      (nativeProjection hC B p) := by
  intro a
  apply split.injective
  change split (nativeProjection hC B p
    (bZ (sA (split a).1) + eZ (sT (split a).2))) = split a
  rw [map_add, map_add,hb,he,hsA (split a).1,hsT (split a).2]
  simp

theorem blowup_section {C : ConstrucoesHodge} (hC : Coerente C)
    (A T B : VariedadeProjetivaLisa) (p q : ℕ)
    (split : ActualHodgeClasses C B p ≃ₗ[ℚ]
      (ActualHodgeClasses C A p × ActualHodgeClasses C T q))
    (bZ : ActualCycles A p →ₗ[ℚ] ActualCycles B p)
    (eZ : ActualCycles T q →ₗ[ℚ] ActualCycles B p)
    (hb : ∀ z, split (nativeProjection hC B p (bZ z)) =
      (nativeProjection hC A p z, 0))
    (he : ∀ z, split (nativeProjection hC B p (eZ z)) =
      (0, nativeProjection hC T q z))
    (hsA : SectionAt hC A p) (hsT : SectionAt hC T q) :
    SectionAt hC B p := by
  obtain ⟨sA,hsA⟩ := hsA
  obtain ⟨sT,hsT⟩ := hsT
  exact ⟨blowupSection hC A T B p q split bZ eZ sA sT,
    blowupSection_rightInverse hC A T B p q split bZ eZ hb he sA sT hsA hsT⟩

/-- Actual codimension-two Hilbert-square cycle expression:
    one native decomposition, two actual source cycle sections and degree-two
    push-pull descend every native rational Hodge class. In a geometric Hilbert
    square application A=S×S, T=S, B=Bl_Δ(S×S) and X=S^[2].
    The actual geometry of those identifications is not replaced by this theorem. -/
theorem hilbertSquare_middle_section {C : ConstrucoesHodge} (hC : Coerente C)
    (A T B X : VariedadeProjetivaLisa)
    (split : ActualHodgeClasses C B 2 ≃ₗ[ℚ]
      (ActualHodgeClasses C A 2 × ActualHodgeClasses C T 1))
    (bZ : ActualCycles A 2 →ₗ[ℚ] ActualCycles B 2)
    (eZ : ActualCycles T 1 →ₗ[ℚ] ActualCycles B 2)
    (hb : ∀ z, split (nativeProjection hC B 2 (bZ z)) =
      (nativeProjection hC A 2 z,0))
    (he : ∀ z, split (nativeProjection hC B 2 (eZ z)) =
      (0,nativeProjection hC T 1 z))
    (pullH : ActualHodgeClasses C X 2 →ₗ[ℚ] ActualHodgeClasses C B 2)
    (pushH : ActualHodgeClasses C B 2 →ₗ[ℚ] ActualHodgeClasses C X 2)
    (pushZ : ActualCycles B 2 →ₗ[ℚ] ActualCycles X 2)
    (hcomm : ∀ z, nativeProjection hC X 2 (pushZ z) =
      pushH (nativeProjection hC B 2 z))
    (hdeg : ∀ a, pushH (pullH a) = (2 : ℚ) • a)
    (hsA : SectionAt hC A 2) (hsT : SectionAt hC T 1) :
    SectionAt hC X 2 :=
  finiteDegree_section hC B X 2 2 (by norm_num) pullH pushH pushZ hcomm hdeg
    (blowup_section hC A T B 2 1 split bZ eZ hb he hsA hsT)

/-- The actual chosen source and target have their original rational Hodge
    and cycle types. This states the genuine pointwise consequence without
    asserting a faithful blow-up or finite quotient structure was constructed. -/
theorem hilbertSquare_middle_native {C : ConstrucoesHodge} (hC : Coerente C)
    (X : VariedadeProjetivaLisa) (hs : SectionAt hC X 2)
    (a : H2p (C.an X) 2) (ha : ATK.L3Base.IsHodgeClass (C.hodge X 2) a) :
    ∃ z ∈ CiclosCodim X.X 2, C.cl X 2 z = a :=
  (section_iff_native hC X 2).mp hs a ha

#print axioms degreeDescendedSection
#print axioms degreeDescended_rightInverse
#print axioms finiteDegree_section
#print axioms blowupSection
#print axioms blowupSection_rightInverse
#print axioms blowup_section
#print axioms hilbertSquare_middle_section
#print axioms hilbertSquare_middle_native
end
end ATK.HodgeGeometricCorrespondence540
