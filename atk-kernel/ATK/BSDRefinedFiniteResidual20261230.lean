import ATK.BSDRefinedFiniteForced
import ATK.BSDTamagawaFiniteSupport20261231
import ATK.LEGIShaExponentReconstruction20261230
import ATK.LEGIShaExactPrimeSpectrum20261230
open Classical WeierstrassCurve
open scoped BigOperators
namespace ATK.BSDRefinedFiniteResidual
open ATK.BSDRefinada ATK.BSDRefinedFiniteForced ATK.BSDTamagawaFiniteSupport
open ATK.BSDInvariantes ATK.L4Base
open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions
open ATK.LEGIShaExponentReconstruction ATK.LEGIShaExactPrimeSpectrum

/-- The refined coefficient's arithmetic side has only genuine finite
products once the proposed positive exponent satisfies all prime residuals.
No infinite cardinality is converted to zero as a successful proof. -/
noncomputable def finiteArithmeticProduct (E : WeierstrassCurve ℚ) (M : ℕ) : ℝ :=
  periodo E * regulador E * (∏ v ∈ tamagawaBadPlaces E, fatorTamagawa E v : ℕ) *
    (∏ p ∈ M.factorization.support, p^(∑ k ∈ Finset.range (M.factorization p), imageRank (sha E) p k) : ℕ)

theorem card_sha_eq_layer_of_annihilator (E : WeierstrassCurve ℚ) (M : ℕ)
    (h : ∀ x : sha E, M • x=0) : Nat.card (sha E)=Nat.card (layer (sha E) M) := by
  let e : sha E ≃ layer (sha E) M :=
    ⟨fun x => ⟨x,h x⟩,Subtype.val,fun _ => rfl,fun _ => Subtype.ext rfl⟩
  exact Nat.card_congr e

theorem finiteArithmeticProduct_eq_original (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M : ℕ) (hM : 0<M)
    (hzero : ∀ p : ℕ, p.Prime → imageRank (sha E) p (M.factorization p)=0) :
    finiteArithmeticProduct E M=realArithmeticProduct E := by
  have hkill := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr hzero
  have hc := card_sha_eq_layer_of_annihilator E M hkill
  rw [sha_exact_prime_rank_product E M hM] at hc
  unfold finiteArithmeticProduct realArithmeticProduct
  rw [tamagawa_eq_explicit_finite_prod E,hc]

/-- The original refined BSD coefficient becomes a finite arithmetic
equation plus the genuine independent prime residual of a proposed exponent.
All primes (including those outside the candidate support) remain checked. -/
def ExactFiniteResidualCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ (Lc : LFunctionContinued E) (M : ℕ),
    0<M ∧ (∀ p : ℕ, p.Prime → imageRank (sha E) p (M.factorization p)=0) ∧
      (coefLider Lc).re * (ordemTorsao E : ℝ)^2=finiteArithmeticProduct E M

theorem exact_crossProduct_iff_finite_residual :
    ExactRealCrossProductGlobal ↔ ExactFiniteResidualCoefficientGlobal := by
  constructor
  · intro h E hE
    letI := hE
    obtain ⟨Lc,hLc⟩ := h E hE
    have hformula := (formula_iff_realCrossProduct E hE).mpr ⟨Lc,hLc⟩
    haveI : Finite (sha E) := hformula.1
    let M := Nat.card (sha E)
    have hM : 0<M := Nat.card_pos
    have hkill (x : sha E) : M • x=0 := card_nsmul_eq_zero'
    have hz := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mp hkill
    exact ⟨Lc,M,hM,hz,by rw [finiteArithmeticProduct_eq_original E M hM hz]; exact hLc⟩
  · intro h E hE
    letI := hE
    obtain ⟨Lc,M,hM,hz,hLc⟩ := h E hE
    exact ⟨Lc,by rwa [finiteArithmeticProduct_eq_original E M hM hz] at hLc⟩

theorem refinedOpen_iff_finite_residual :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ ExactFiniteResidualCoefficientGlobal :=
  refinedOpen_iff_real_crossProduct_global.trans exact_crossProduct_iff_finite_residual

#print axioms card_sha_eq_layer_of_annihilator
#print axioms finiteArithmeticProduct_eq_original
#print axioms exact_crossProduct_iff_finite_residual
#print axioms refinedOpen_iff_finite_residual
end ATK.BSDRefinedFiniteResidual
