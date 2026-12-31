import HodgeConcreteExternalSector540
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.AlgebraicGeometry.Properties
namespace ATK.HodgeNativePointCorrespondence541
open AlgebraicGeometry CategoryTheory ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeFaithfulSection538 ATK.HodgeGeometricCorrespondence540
open scoped BigOperators
noncomputable section

/-- On the actual projective scheme carrier, locally finite rational cycles
    are finitely supported. This is the exact support, not a surrogate vector. -/
def cycleFinsupp (W : VariedadeProjetivaLisa)
    (z : AlgebraicCycle W.X ℚ) : W.X →₀ ℚ := by
  classical
  exact {
    support := (cycle_support_finite W z).toFinset
    toFun := z
    mem_support_toFun := by intro x; simp }

def cycleFinsuppLinear (W : VariedadeProjetivaLisa) :
    AlgebraicCycle W.X ℚ →ₗ[ℚ] (W.X →₀ ℚ) where
  toFun := cycleFinsupp W
  map_add' := by intro x y; ext t; rfl
  map_smul' := by intro a x; ext t; rfl

theorem cycleFinsupp_singleton (W : VariedadeProjetivaLisa) (x : W.X) :
    cycleFinsupp W (codimSingletonCycle W x 1) = Finsupp.single x 1 := by
  classical
  ext y
  change codimSingletonCycle W x 1 y = Finsupp.single x 1 y
  by_cases hy : y=x
  · subst y; simp [codimSingletonCycle_apply]
  · simp [codimSingletonCycle_apply,Finsupp.single_apply,hy,Ne.symm hy]

/-- A family of genuine target cycles on the scheme points uniquely extends
    to a rational linear map on all actual source cycles. -/
def pointTransfer (W V : VariedadeProjetivaLisa)
    (F : W.X → AlgebraicCycle V.X ℚ) :
    AlgebraicCycle W.X ℚ →ₗ[ℚ] AlgebraicCycle V.X ℚ :=
  (Finsupp.linearCombination ℚ F).comp (cycleFinsuppLinear W)

theorem pointTransfer_singleton (W V : VariedadeProjetivaLisa)
    (F : W.X → AlgebraicCycle V.X ℚ) (x : W.X) :
    pointTransfer W V F (codimSingletonCycle W x 1) = F x := by
  change Finsupp.linearCombination ℚ F (cycleFinsupp W (codimSingletonCycle W x 1)) = F x
  rw [cycleFinsupp_singleton, Finsupp.linearCombination_single, one_smul]

theorem pointTransfer_admissible (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (F : W.X → AlgebraicCycle V.X ℚ)
    (hF : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      F x ∈ CiclosCodim V.X q)
    (z : AlgebraicCycle W.X ℚ) (hz : z ∈ CiclosCodim W.X p) :
    pointTransfer W V F z ∈ CiclosCodim V.X q := by
  classical
  change _ ∈ ciclosCodimSubmodule V.X q
  rw [cycle_expansion W z]
  simp only [map_sum,map_smul,pointTransfer_singleton]
  apply Submodule.sum_mem
  intro x hx
  apply Submodule.smul_mem
  have hmem : x ∈ z.support := by simpa using hx
  exact hF x (hz x hmem)

def pointTransferCodim (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (F : W.X → AlgebraicCycle V.X ℚ)
    (hF : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      F x ∈ CiclosCodim V.X q) :
    ActualCycles W p →ₗ[ℚ] ActualCycles V q :=
  LinearMap.codRestrict (ActualCycles V q)
    ((pointTransfer W V F).comp (ActualCycles W p).subtype)
    (fun z => pointTransfer_admissible W V p q F hF z z.property)

/-- The whole original all-cycle class square reduces to the point generator
    identities. No independent arbitrary linear cycle transport is needed. -/
theorem pointTransfer_cl {C : ConstrucoesHodge} (hC : Coerente C)
    (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (F : W.X → AlgebraicCycle V.X ℚ)
    (U : H2p (C.an W) p →ₗ[ℚ] H2p (C.an V) q)
    (hP : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      C.cl V q (F x) = U (C.cl W p (codimSingletonCycle W x 1)))
    (z : AlgebraicCycle W.X ℚ) (hz : z ∈ CiclosCodim W.X p) :
    C.cl V q (pointTransfer W V F z) = U (C.cl W p z) := by
  change ((clLinear hC V q).comp (pointTransfer W V F)) z =
     (U.comp (clLinear hC W p)) z
  apply cl_eq_on_codim_of_points W p _ _ _ z hz
  intro x hx
  change C.cl V q (pointTransfer W V F (codimSingletonCycle W x 1)) =
    U (C.cl W p (codimSingletonCycle W x 1))
  rw [pointTransfer_singleton]
  exact hP x hx

def restrictHodge {C : ConstrucoesHodge}
    (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (U : H2p (C.an W) p →ₗ[ℚ] H2p (C.an V) q)
    (hU : ∀ a ∈ ActualHodgeClasses C W p, U a ∈ ActualHodgeClasses C V q) :
    ActualHodgeClasses C W p →ₗ[ℚ] ActualHodgeClasses C V q :=
  LinearMap.codRestrict (ActualHodgeClasses C V q)
    (U.comp (ActualHodgeClasses C W p).subtype) (fun a => hU a a.property)

theorem nativePointTransfer_square {C : ConstrucoesHodge} (hC : Coerente C)
    (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (F : W.X → AlgebraicCycle V.X ℚ)
    (hF : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      F x ∈ CiclosCodim V.X q)
    (U : H2p (C.an W) p →ₗ[ℚ] H2p (C.an V) q)
    (hU : ∀ a ∈ ActualHodgeClasses C W p, U a ∈ ActualHodgeClasses C V q)
    (hP : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      C.cl V q (F x) = U (C.cl W p (codimSingletonCycle W x 1)))
    (z : ActualCycles W p) :
    nativeProjection hC V q (pointTransferCodim W V p q F hF z) =
      restrictHodge W V p q U hU (nativeProjection hC W p z) := by
  apply Subtype.ext
  exact pointTransfer_cl hC W V p q F U hP z z.property

/-- Actual scheme open immersion preserves stalk Krull codimension.
    Extension of generic-point cycles is therefore defined on codimension-p
    cycles. In particular a scheme isomorphism has this genuine cycle map. -/
theorem immersion_preserves_codim (W V : VariedadeProjetivaLisa)
    (f : W.X ⟶ V.X) [IsOpenImmersion f] (x : W.X) :
    ringKrullDim (V.X.presheaf.stalk (f x)) = ringKrullDim (W.X.presheaf.stalk x) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    coheight_eq_of_isOpenImmersion f]

def immersionCycleMap (W V : VariedadeProjetivaLisa) (p : ℕ)
    (f : W.X ⟶ V.X) [IsOpenImmersion f] :
    ActualCycles W p →ₗ[ℚ] ActualCycles V p :=
  pointTransferCodim W V p p (fun x => codimSingletonCycle V (f x) 1)
    (fun x hx => codimSingletonCycle_codim V p (f x) (by rw [immersion_preserves_codim W V f x,hx]) 1)

theorem immersion_cycle_square {C : ConstrucoesHodge} (hC : Coerente C)
    (W V : VariedadeProjetivaLisa) (p : ℕ)
    (f : W.X ⟶ V.X) [IsOpenImmersion f]
    (U : H2p (C.an W) p →ₗ[ℚ] H2p (C.an V) p)
    (hU : ∀ a ∈ ActualHodgeClasses C W p, U a ∈ ActualHodgeClasses C V p)
    (hP : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      C.cl V p (codimSingletonCycle V (f x) 1) =
        U (C.cl W p (codimSingletonCycle W x 1)))
    (z : ActualCycles W p) :
    nativeProjection hC V p (immersionCycleMap W V p f z) =
      restrictHodge W V p p U hU (nativeProjection hC W p z) :=
  nativePointTransfer_square hC W V p p _ _ U hU hP z

/-- Replace the previous free push-cycle map and full commuting square by
    explicit point-image cycles and their pointwise class identities. The
    independent geometric push-pull degree identity remains explicit. -/
theorem finiteDegree_from_pointwise {C : ConstrucoesHodge} (hC : Coerente C)
    (Y X : VariedadeProjetivaLisa) (p : ℕ) (d : ℚ) (hd : d ≠ 0)
    (F : Y.X → AlgebraicCycle X.X ℚ)
    (hF : ∀ x, ringKrullDim (Y.X.presheaf.stalk x) = p →
      F x ∈ CiclosCodim X.X p)
    (U : H2p (C.an Y) p →ₗ[ℚ] H2p (C.an X) p)
    (hU : ∀ a ∈ ActualHodgeClasses C Y p, U a ∈ ActualHodgeClasses C X p)
    (hP : ∀ x, ringKrullDim (Y.X.presheaf.stalk x) = p →
      C.cl X p (F x) = U (C.cl Y p (codimSingletonCycle Y x 1)))
    (pullH : ActualHodgeClasses C X p →ₗ[ℚ] ActualHodgeClasses C Y p)
    (hdeg : ∀ a, restrictHodge Y X p p U hU (pullH a) = d • a)
    (hs : SectionAt hC Y p) : SectionAt hC X p :=
  finiteDegree_section hC Y X p d hd pullH (restrictHodge Y X p p U hU)
    (pointTransferCodim Y X p p F hF)
    (nativePointTransfer_square hC Y X p p F hF U hU hP) hdeg hs

/-- Both maps in the actual codimension-two blow-up section are reconstructed
    from independently established images of generic-point cycles. -/
theorem blowup_from_pointwise {C : ConstrucoesHodge} (hC : Coerente C)
    (A T B : VariedadeProjetivaLisa) (p q : ℕ)
    (split : ActualHodgeClasses C B p ≃ₗ[ℚ]
      (ActualHodgeClasses C A p × ActualHodgeClasses C T q))
    (FA : A.X → AlgebraicCycle B.X ℚ)
    (FT : T.X → AlgebraicCycle B.X ℚ)
    (hFA : ∀ x, ringKrullDim (A.X.presheaf.stalk x) = p →
      FA x ∈ CiclosCodim B.X p)
    (hFT : ∀ x, ringKrullDim (T.X.presheaf.stalk x) = q →
      FT x ∈ CiclosCodim B.X p)
    (UA : H2p (C.an A) p →ₗ[ℚ] H2p (C.an B) p)
    (UT : H2p (C.an T) q →ₗ[ℚ] H2p (C.an B) p)
    (hUA : ∀ a ∈ ActualHodgeClasses C A p, UA a ∈ ActualHodgeClasses C B p)
    (hUT : ∀ a ∈ ActualHodgeClasses C T q, UT a ∈ ActualHodgeClasses C B p)
    (hPA : ∀ x, ringKrullDim (A.X.presheaf.stalk x) = p →
      C.cl B p (FA x) = UA (C.cl A p (codimSingletonCycle A x 1)))
    (hPT : ∀ x, ringKrullDim (T.X.presheaf.stalk x) = q →
      C.cl B p (FT x) = UT (C.cl T q (codimSingletonCycle T x 1)))
    (hSplitA : ∀ a, split (restrictHodge A B p p UA hUA a) = (a,0))
    (hSplitT : ∀ a, split (restrictHodge T B q p UT hUT a) = (0,a))
    (hsA : SectionAt hC A p) (hsT : SectionAt hC T q) :
    SectionAt hC B p := by
  apply blowup_section hC A T B p q split
    (pointTransferCodim A B p p FA hFA) (pointTransferCodim T B q p FT hFT)
  · intro z
    rw [nativePointTransfer_square hC A B p p FA hFA UA hUA hPA z, hSplitA]
  · intro z
    rw [nativePointTransfer_square hC T B q p FT hFT UT hUT hPT z, hSplitT]
  · exact hsA
  · exact hsT

/-- Surjective genuine Hodge transport suffices when its actual cycle map
    has been reconstructed from point images; no inverse cycle map is needed. -/
theorem section_from_surjective_points {C : ConstrucoesHodge} (hC : Coerente C)
    (W V : VariedadeProjetivaLisa) (p q : ℕ)
    (F : W.X → AlgebraicCycle V.X ℚ)
    (hF : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      F x ∈ CiclosCodim V.X q)
    (U : H2p (C.an W) p →ₗ[ℚ] H2p (C.an V) q)
    (hU : ∀ a ∈ ActualHodgeClasses C W p, U a ∈ ActualHodgeClasses C V q)
    (hP : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = p →
      C.cl V q (F x) = U (C.cl W p (codimSingletonCycle W x 1)))
    (hSurj : Function.Surjective (restrictHodge W V p q U hU))
    (hs : SectionAt hC W p) : SectionAt hC V q := by
  apply (section_iff_surj hC V q).mpr
  intro a
  obtain ⟨b,hb⟩ := hSurj a
  obtain ⟨z,hz⟩ := (section_iff_surj hC W p).mp hs b
  exact ⟨pointTransferCodim W V p q F hF z, by
    rw [nativePointTransfer_square hC W V p q F hF U hU hP z,hz,hb]⟩

/-- Exact B5 near-top sector: in a genuine geometric application U is cup
    product by the ample class power dim−2 and F(x) is the actual intersection
    cycle of the divisor with that power. Only the point class comparison is
    needed, rather than a separately assumed arbitrary cycle operator. -/
theorem nearTop_from_divisor_points {C : ConstrucoesHodge} (hC : Coerente C)
    (W : VariedadeProjetivaLisa)
    (F : W.X → AlgebraicCycle W.X ℚ)
    (hF : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = 1 →
      F x ∈ CiclosCodim W.X (W.n-1))
    (U : H2p (C.an W) 1 →ₗ[ℚ] H2p (C.an W) (W.n-1))
    (hU : ∀ a ∈ ActualHodgeClasses C W 1, U a ∈ ActualHodgeClasses C W (W.n-1))
    (hP : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = 1 →
      C.cl W (W.n-1) (F x) = U (C.cl W 1 (codimSingletonCycle W x 1)))
    (hSurj : Function.Surjective (restrictHodge W W 1 (W.n-1) U hU))
    (hs : SectionAt hC W 1) : SectionAt hC W (W.n-1) :=
  section_from_surjective_points hC W W 1 (W.n-1) F hF U hU hP hSurj hs

#print axioms cycleFinsupp
#print axioms cycleFinsuppLinear
#print axioms cycleFinsupp_singleton
#print axioms pointTransfer
#print axioms pointTransfer_singleton
#print axioms pointTransfer_admissible
#print axioms pointTransferCodim
#print axioms pointTransfer_cl
#print axioms restrictHodge
#print axioms nativePointTransfer_square
#print axioms immersion_preserves_codim
#print axioms immersionCycleMap
#print axioms immersion_cycle_square
#print axioms finiteDegree_from_pointwise
#print axioms blowup_from_pointwise
#print axioms section_from_surjective_points
#print axioms nearTop_from_divisor_points
end
end ATK.HodgeNativePointCorrespondence541

namespace HodgeHistoricalFiniteSpan541
open MCore ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeFaithfulSection538
open scoped BigOperators
noncomputable section

/-- Exact encoding of every rational coefficient in the original #1152 syntax,
    retaining the numerator and positive denominator. -/
def encodeRat (r : ℚ) : HodgeRationalCoeffEncoding :=
  ⟨r.num,r.den,r.den_pos⟩

def decodeRat (r : HodgeRationalCoeffEncoding) : ℚ :=
  (r.numerator : ℚ) / r.denominator

theorem decode_encode (r : ℚ) : decodeRat (encodeRat r) = r := by
  exact Rat.num_div_den r

/-- Historical finite-span terms are generated from actual admissible scheme
    point classes, with the original arithmetic operations interpreted in
    the actual native rational cohomology type. -/
theorem spanSum_from_native_points
    {D : ClayHodgeData} {G : HodgePrizeGeometryCore D}
    {K : HodgePrizeClassCore D G} (O : HodgeRationalCohomologyOperations D G K)
    (C : ConstrucoesHodge) (W : VariedadeProjetivaLisa)
    (e : D.Cohomology G.Xsurgery (2 * K.p) ≃ H2p (C.an W) K.p)
    (h0 : e O.zero = 0)
    (hadd : ∀ a b, e (O.add a b) = e a + e b)
    (hsmul : ∀ r a, e (O.qsmul r a) = decodeRat r • e a)
    (hpoint : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = K.p →
      ∃ Z : D.AlgebraicCycle G.Xsurgery K.p,
        e (D.cycleClass Z) = C.cl W K.p (codimSingletonCycle W x 1))
    (w : W.X → ℚ) (s : Finset W.X)
    (hs : ∀ x ∈ s, ringKrullDim (W.X.presheaf.stalk x) = K.p) :
    ∃ terms : List (HodgeCycleSpanTerm D G K),
      e (finiteSpanEval O terms) = ∑ x ∈ s, w x • C.cl W K.p (codimSingletonCycle W x 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[],by simpa [finiteSpanEval] using h0⟩
  | @insert x s hxs ih =>
    obtain ⟨Z,hZ⟩ := hpoint x (hs x (Finset.mem_insert_self x s))
    obtain ⟨ts,hts⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    refine ⟨⟨encodeRat (w x),Z⟩ :: ts,?_⟩
    simp only [finiteSpanEval]
    rw [hadd,hsmul,decode_encode,hZ,hts,Finset.sum_insert hxs]

/-- The historic full finite-span completeness field is now derived rather
    than assumed. Its remaining independent obligations are the actual
    cohomology equivalence, operation fidelity and point-class realization. -/
theorem historical_completeness_from_native_points
    {D : ClayHodgeData} {G : HodgePrizeGeometryCore D}
    {K : HodgePrizeClassCore D G} (O : HodgeRationalCohomologyOperations D G K)
    {C : ConstrucoesHodge} (hC : Coerente C) (W : VariedadeProjetivaLisa)
    (e : D.Cohomology G.Xsurgery (2 * K.p) ≃ H2p (C.an W) K.p)
    (h0 : e O.zero = 0)
    (hadd : ∀ a b, e (O.add a b) = e a + e b)
    (hsmul : ∀ r a, e (O.qsmul r a) = decodeRat r • e a)
    (hA : ∀ a, D.isRationalLinearCombinationOfCycleClasses a ↔
      ∃ z ∈ CiclosCodim W.X K.p, C.cl W K.p z = e a)
    (hpoint : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = K.p →
      ∃ Z : D.AlgebraicCycle G.Xsurgery K.p,
        e (D.cycleClass Z) = C.cl W K.p (codimSingletonCycle W x 1)) :
    HodgeFiniteSpanCompleteness O := by
  classical
  intro a ha
  obtain ⟨z,hz,hcl⟩ := (hA a).mp ha
  let s := (cycle_support_finite W z).toFinset
  have hs : ∀ x ∈ s, ringKrullDim (W.X.presheaf.stalk x) = K.p := by
    intro x hx
    apply hz x
    simpa [s] using hx
  obtain ⟨ts,hts⟩ := spanSum_from_native_points O C W e h0 hadd hsmul hpoint z s hs
  change e (finiteSpanEval O ts) =
    ∑ x ∈ (cycle_support_finite W z).toFinset, z x • C.cl W K.p (codimSingletonCycle W x 1) at hts
  rw [← cycleClass_finite_sum hC W K.p z,hcl] at hts
  exact ⟨ts,e.injective hts⟩

/-- Exact historical separator consumer without an independent completeness
    assumption. On a faithful native sector with a supplied cycle section, the
    historical separating invariant is impossible. This excludes no
    counterexample outside that sector. -/
theorem separator_incompatible_native_points
    {D : ClayHodgeData} {G : HodgePrizeGeometryCore D}
    {K : HodgePrizeClassCore D G} (O : HodgeRationalCohomologyOperations D G K)
    (Sep : HodgeFiniteWitnessSeparator O)
    {C : ConstrucoesHodge} (hC : Coerente C) (W : VariedadeProjetivaLisa)
    (e : D.Cohomology G.Xsurgery (2 * K.p) ≃ H2p (C.an W) K.p)
    (h0 : e O.zero = 0)
    (hadd : ∀ a b, e (O.add a b) = e a + e b)
    (hsmul : ∀ r a, e (O.qsmul r a) = decodeRat r • e a)
    (hA : ∀ a, D.isRationalLinearCombinationOfCycleClasses a ↔
      ∃ z ∈ CiclosCodim W.X K.p, C.cl W K.p z = e a)
    (hpoint : ∀ x, ringKrullDim (W.X.presheaf.stalk x) = K.p →
      ∃ Z : D.AlgebraicCycle G.Xsurgery K.p,
        e (D.cycleClass Z) = C.cl W K.p (codimSingletonCycle W x 1))
    (hH : ATK.L3Base.IsHodgeClass (C.hodge W K.p) (e K.h))
    (hs : SectionAt hC W K.p) : False := by
  have comp := historical_completeness_from_native_points O hC W e h0 hadd hsmul hA hpoint
  have hAlg := (hA K.h).mpr ((section_iff_native hC W K.p).mp hs (e K.h) hH)
  exact (finiteWitnessSeparator_proves_notAlgebraic O comp Sep) hAlg

#print axioms encodeRat
#print axioms decode_encode
#print axioms spanSum_from_native_points
#print axioms historical_completeness_from_native_points
#print axioms separator_incompatible_native_points
#print axioms MCore.finiteWitnessSeparator_proves_notAlgebraic
end
end HodgeHistoricalFiniteSpan541
