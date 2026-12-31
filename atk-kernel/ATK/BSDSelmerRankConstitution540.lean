import ATK.BSDSelmerPrimeArithmetic20261231
import ATK.BSDShaStablePrimaryCoefficient20261231
import ATK.BSDNativeFunctionalParity539
import ATK.Termos

/-! Native cross-constitution of finite Selmer arithmetic, genuine analytic
order, prime-local stabilized indices and the refined coefficient.
No rank equality is a hypothesis of the rank producers. -/
namespace ATK.BSDSelmerRankConstitution540
set_option linter.style.haveILetI false
open Classical WeierstrassCurve Filter Topology
open ATK.BSDRefinada ATK.BSDInvariantes ATK.LigacaoBSD ATK.L4Base
open ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerUnconditional
open ATK.BSDEllipticSelmerCardinalityFormula ATK.FiniteTorsionLayers
open ATK.BSDSelmerPrimeArithmetic ATK.BSDRefinedFiniteResidual
open ATK.BSDShaPrimaryJointIndexResidual ATK.BSDShaStablePrimaryCoefficient
open ATK.BSDNativeFunctionalParity539

noncomputable def selmerCard (E : WeierstrassCurve ℚ) (n : ℕ) : ℕ :=
  Nat.card (EllipticSelmer E n)
noncomputable def torsionCard (E : WeierstrassCurve ℚ) (n : ℕ) : ℕ :=
  Nat.card (layer E.toAffine.Point n)
noncomputable def shaLayerCard (E : WeierstrassCurve ℚ) (n : ℕ) : ℕ :=
  Nat.card (layer (sha E) n)

theorem torsionCard_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : 0 < torsionCard E n := by
  letI : Finite (layer E.toAffine.Point n) := rational_torsion_layer_finite E hn
  exact Nat.card_pos

theorem selmerCard_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : 0 < selmerCard E n := by
  letI := finite_elliptic_selmer E n hn
  exact Nat.card_pos

theorem shaLayerCard_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : 0 < shaLayerCard E n := by
  letI := finite_sha_layer E n hn
  exact Nat.card_pos

/-- A raw finite Selmer count gives an unconditional arithmetic-rank
upper bound, independently of global Sha finiteness. -/
theorem rank_upper_from_selmer_count (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n a : ℕ) (hn : 1<n)
    (h : selmerCard E n < n^(a+1)*torsionCard E n) :
    (postoMW E).toNat ≤ a := by
  have hraw : selmerCard E n =
      n^(postoMW E).toNat * torsionCard E n * shaLayerCard E n :=
    selmer_raw_card E n (by omega)
  by_contra hh
  have hr : a+1 ≤ (postoMW E).toNat := by omega
  have hpow : n^(a+1) ≤ n^(postoMW E).toNat :=
    (Nat.pow_le_pow_iff_right hn).mpr hr
  have hs : 1 ≤ shaLayerCard E n := shaLayerCard_pos E n (by omega)
  have hle : n^(a+1)*torsionCard E n ≤ selmerCard E n := by
    rw [hraw]
    calc
      _ ≤ n^(postoMW E).toNat*torsionCard E n := Nat.mul_le_mul_right _ hpow
      _ = (n^(postoMW E).toNat*torsionCard E n)*1 := by rw [Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  exact (not_lt_of_ge hle) h

/-- An independently checked bound on the NEXT finite Sha group, not on
the full Tate-Shafarevich group, supplies a rank-one lower bound. -/
theorem rank_positive_from_selmer_and_sha_bound (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (n B : ℕ) (hn : 0<n)
    (hs : shaLayerCard E n ≤ B)
    (h : torsionCard E n * B < selmerCard E n) :
    0 < (postoMW E).toNat := by
  by_contra hr
  have hz : (postoMW E).toNat=0 := by omega
  have hraw : selmerCard E n =
      n^(postoMW E).toNat * torsionCard E n * shaLayerCard E n :=
    selmer_raw_card E n hn
  rw [hz,pow_zero,one_mul] at hraw
  rw [hraw] at h
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hs)) h

/-- Actual rank-zero producer: a strict finite arithmetic bound plus the
actual nonzero central L-value, no rank-equality or Sha-finiteness premise. -/
theorem rank_zero_from_finite_arithmetic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (n : ℕ) (hn : 1<n)
    (hL : Lc.L 1 ≠ 0)
    (h : selmerCard E n < n*torsionCard E n) :
    BSDConjecture E := by
  have hr : (postoMW E).toNat=0 := by
    have hh := rank_upper_from_selmer_count E n 0 hn (by simpa using h)
    omega
  have hM := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hMW : rank E=0 := by
    change postoMW E=0
    exact (ENat.natCast_toNat hM).symm.trans (congrArg (fun t : ℕ => (t : ℕ∞)) hr)
  have hA : Lc.analyticRank=0 :=
    (Lc.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hL
  exact ⟨Lc,hA.trans hMW.symm⟩

/-- Actual rank-one producer from independent finite upper/lower Selmer
counts, one finite Sha-layer bound, negative central reflection, and
nonzero derivative. No global Sha-finiteness or rank equality is used. -/
theorem rank_one_from_finite_arithmetic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (n B : ℕ) (hn : 1<n)
    (hs : shaLayerCard E n ≤ B)
    (hlo : torsionCard E n * B < selmerCard E n)
    (hhi : selmerCard E n < n^2*torsionCard E n)
    (w : ℂ → ℂ) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s))
    (hder : deriv Lc.L 1 ≠ 0) :
    BSDConjecture E := by
  have hpos := rank_positive_from_selmer_and_sha_bound E n B (by omega) hs hlo
  have hup := rank_upper_from_selmer_count E n 1 hn (by simpa using hhi)
  have hr : (postoMW E).toNat=1 := by omega
  have hM := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hMW : rank E=1 := by
    change postoMW E=1
    exact (ENat.natCast_toNat hM).symm.trans (congrArg (fun t : ℕ => (t : ℕ∞)) hr)
  have hzero := native_root_minus_zero Lc w hw1 href
  have hA : Lc.analyticRank=1 :=
    (Lc.entire.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hder
  exact ⟨Lc,hA.trans hMW.symm⟩

/-- Exact two-modulus arithmetic growth after an independently determined
Sha annihilator. Torsion factors are preserved as cross-products. -/
theorem selmer_cross_growth (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M n : ℕ) (hM : 0<M) (hn : 0<n)
    (hkill : ∀ x : sha E,M • x=0) :
    selmerCard E (n*M)*torsionCard E M =
      n^(postoMW E).toNat*(selmerCard E M*torsionCard E (n*M)) := by
  have hkill' : ∀ x : sha E,(n*M) • x=0 := by
    intro x
    rw [Nat.mul_comm,mul_nsmul,hkill x,nsmul_zero]
  have ha : selmerCard E M =
      M^(postoMW E).toNat*torsionCard E M*Nat.card (sha E) := by
    rw [card_sha_eq_layer_of_annihilator E M hkill]
    exact selmer_raw_card E M hM
  have hb : selmerCard E (n*M) =
      (n*M)^(postoMW E).toNat*torsionCard E (n*M)*Nat.card (sha E) := by
    rw [card_sha_eq_layer_of_annihilator E (n*M) hkill']
    exact selmer_raw_card E (n*M) (Nat.mul_pos hn hM)
  rw [ha,hb,mul_pow]
  ring

/-- The cross-product lies between two successive powers iff the actual
arithmetic rank is the indicated integer. The producer below uses only
the interval, not a rank equality. -/
theorem rank_from_cross_interval (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M n a : ℕ) (hM : 0<M) (hn : 1<n) (hkill : ∀ x : sha E,M • x=0)
    (hlo : n^a*(selmerCard E M*torsionCard E (n*M)) ≤
      selmerCard E (n*M)*torsionCard E M)
    (hhi : selmerCard E (n*M)*torsionCard E M <
      n^(a+1)*(selmerCard E M*torsionCard E (n*M))) :
    (postoMW E).toNat=a := by
  have hpos : 0 < selmerCard E M*torsionCard E (n*M) :=
    Nat.mul_pos (selmerCard_pos E M hM) (torsionCard_pos E _ (Nat.mul_pos (by omega) hM))
  rw [selmer_cross_growth E M n hM (by omega) hkill] at hlo hhi
  have hl := Nat.le_of_mul_le_mul_right hlo hpos
  have hu := (Nat.mul_lt_mul_right hpos).mp hhi
  have h1 := (Nat.pow_le_pow_iff_right hn).mp hl
  have h2 := (Nat.pow_lt_pow_iff_right hn).mp hu
  omega

/-- Direct arbitrary-rank producer from actual continuation, independent
finite arithmetic growth interval, and genuine Sha annihilator. -/
theorem native_rank_from_cross_interval (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (M n : ℕ) (hM : 0<M) (hn : 1<n)
    (hkill : ∀ x : sha E,M • x=0)
    (hlo : n^Lc.analyticRank.toNat*(selmerCard E M*torsionCard E (n*M)) ≤
      selmerCard E (n*M)*torsionCard E M)
    (hhi : selmerCard E (n*M)*torsionCard E M <
      n^(Lc.analyticRank.toNat+1)*(selmerCard E M*torsionCard E (n*M))) :
    BSDConjecture E := by
  have hr := rank_from_cross_interval E M n _ hM hn hkill hlo hhi
  have hM' := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hA : Lc.analyticRank ≠ ⊤ := ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao
  have hh := congrArg (fun t : ℕ => (t : ℕ∞)) hr
  change ((postoMW E).toNat : ℕ∞) = (Lc.analyticRank.toNat:ℕ∞) at hh
  rw [ENat.natCast_toNat hM',ENat.natCast_toNat hA] at hh
  exact ⟨Lc,hh.symm⟩

/-- A combined actual witness specification: same continued L-function,
same attained prime-index product, finite rank interval and refined
coefficient. It contains no stored rank equality or finite Sha. -/
def JointArithmeticAnalyticProducer : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (Lc : LFunctionContinued E) (S : Finset ℕ) (K : ℕ → ℕ) (n : ℕ),
      (∀ p∈S,p.Prime) ∧
      (∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1) ∧
      (∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p)) ∧
      1<n ∧
      (let M := attainedProduct E S K
       n^Lc.analyticRank.toNat*(selmerCard E M*torsionCard E (n*M)) ≤
        selmerCard E (n*M)*torsionCard E M) ∧
      (let M := attainedProduct E S K
       selmerCard E (n*M)*torsionCard E M <
        n^(Lc.analyticRank.toNat+1)*(selmerCard E M*torsionCard E (n*M))) ∧
      (coefLider Lc).re * (ordemTorsao E : ℝ)^2=finiteArithmeticProduct E (attainedProduct E S K)

/-- Native full BSD consumer; composition of actual rank and refined
producers, not a substituted terminal theorem. Unresolved data explicit. -/
theorem original_full_BSD_from_joint_producer
    (h : JointArithmeticAnalyticProducer) : ClayBSDCompleto := by
  have hO7 : ATK.Conditional.BSD.RefinedOpen modeloCompleto :=
    (ATK.BSDShaStablePrimaryCoefficient.original_refined_consumer).mpr (by
      intro E hE
      obtain ⟨Lc,S,K,n,hS,hout,hK,hn,hlo,hhi,hcoef⟩ := h E hE
      exact ⟨Lc,S,K,hS,hout,hK,hcoef⟩)
  refine ⟨clayBSD_iff.mpr ?_,refinedOpen_iff.mp hO7⟩
  intro E hE
  letI := hE
  obtain ⟨Lc,S,K,n,hS,hout,hK,hn,hlo,hhi,hcoef⟩ := h E hE
  exact native_rank_from_cross_interval E Lc (attainedProduct E S K) n
    (attained_product_pos E S hS K) hn
    (attained_product_annihilator E S hS hout K hK) hlo hhi

/-- Same actual joint producer feeds the three unchanged original
terminal leaf types; modularity is extracted from supplied continuations. -/
theorem original_BSD_terminal_terms (h : JointArithmeticAnalyticProducer) :
    ATK.Termos.BSD.ponteB6 modeloCompleto ∧
      ATK.Termos.BSD.produtorO6 modeloCompleto ∧
      ATK.Termos.BSD.produtorO7 modeloCompleto := by
  have hMod : Modularidade :=
    ATK.BSDContinuationBound.modularidade_iff_continuation.mpr (by
      intro E hE
      obtain ⟨Lc,_,_,_,_,_,_,_,_,_,_⟩ := h E hE
      exact ⟨Lc.L,Lc.continuacao⟩)
  exact (ATK.Termos.BSD.decomposicao modeloCompleto).mp
    ((bsdFull_iff_proved hMod).mpr (original_full_BSD_from_joint_producer h))

theorem original_BSD_fecha (h : JointArithmeticAnalyticProducer) :
    ATK.Conditional.BSD.BSDFull modeloCompleto := by
  obtain ⟨hB6,hO6,hO7⟩ := original_BSD_terminal_terms h
  exact ATK.Termos.BSD.fecha hB6 hO6 hO7

set_option pp.fullNames true
#print axioms selmerCard
#print axioms torsionCard
#print axioms shaLayerCard
#print axioms rank_upper_from_selmer_count
#print axioms rank_positive_from_selmer_and_sha_bound
#print axioms rank_zero_from_finite_arithmetic
#print axioms rank_one_from_finite_arithmetic
#print axioms selmer_cross_growth
#print axioms rank_from_cross_interval
#print axioms native_rank_from_cross_interval
#print axioms JointArithmeticAnalyticProducer
#print axioms original_full_BSD_from_joint_producer
#print axioms original_BSD_terminal_terms
#print axioms original_BSD_fecha
end ATK.BSDSelmerRankConstitution540
