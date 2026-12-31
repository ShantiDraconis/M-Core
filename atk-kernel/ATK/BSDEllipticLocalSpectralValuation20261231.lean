import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import ATK.BSDEllipticInertiaFixed20261230
import ATK.BSDEllipticLocalValuationModel20261230
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Polynomial.Eval.Subring

open scoped NNReal
open WeierstrassCurve
namespace ATK.BSDEllipticLocalSpectralValuation

section Generic
variable (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- The actual multiplicative valuation of an algebraic extension of a complete
nonarchimedean field, defined by its canonical spectral norm. -/
noncomputable def spectralValuation : Valuation L ℝ≥0 where
  toFun x := ⟨spectralNorm K L x,spectralNorm_nonneg x⟩
  map_zero' := NNReal.eq (spectralNorm_zero (K:=K) (L:=L))
  map_one' := NNReal.eq (spectralNorm_one (K:=K) (L:=L))
  map_mul' x y := NNReal.eq (by
    change spectralNorm K L (x*y) = spectralNorm K L x * spectralNorm K L y
    exact (spectralMulAlgNorm K L).map_mul x y)
  map_add_le_max' x y := by
    exact isNonarchimedean_spectralNorm x y

@[simp] theorem spectralValuation_coe (x : L) :
    (spectralValuation K L x : ℝ)=spectralNorm K L x := rfl

/-- The actual base-field norm is unchanged in the algebraic extension. -/
theorem spectralValuation_base (x : K) :
    spectralValuation K L (algebraMap K L x)=‖x‖₊ :=
  NNReal.eq (spectralNorm_extends x)

/-- Every actual K-automorphism preserves the canonical valuation, not merely
a chosen equivalence class of valuations. -/
theorem spectralValuation_gal (σ : Gal(L/K)) (x : L) :
    spectralValuation K L (σ x)=spectralValuation K L x :=
  NNReal.eq (spectralNorm_eq_of_equiv σ x).symm

/-- The integral spectral model has the same unit test on a multiplier from K. -/
theorem spectralValuation_base_unit (x : K) (hx : ‖x‖₊ = 1) :
    IsUnit (⟨algebraMap K L x, by
      change spectralValuation K L (algebraMap K L x) ≤ 1
      rw [spectralValuation_base, hx]⟩ : (spectralValuation K L).valuationSubring) := by
  rw [(spectralValuation K L).valuationSubring.valuation_eq_one_iff]
  have he := (spectralValuation K L).isEquiv_valuation_valuationSubring
  exact le_antisymm
    (by simpa using (he (algebraMap K L x) 1).mp (by rw [spectralValuation_base,hx,map_one]))
    (by simpa using (he 1 (algebraMap K L x)).mp (by rw [spectralValuation_base,hx,map_one]))


instance spectralValuation_hasExtension :
    (NormedField.valuation (K:=K)).HasExtension (spectralValuation K L) where
  val_isEquiv_comap x y := by
    change ‖x‖₊ ≤ ‖y‖₊ ↔ spectralValuation K L (algebraMap K L x) ≤
      spectralValuation K L (algebraMap K L y)
    rw [spectralValuation_base,spectralValuation_base]

/-- The valuation ring of the canonical extended valuation is exactly the
integral closure of the base valuation ring. This supplies the arithmetic
ring needed for the finite-tower inertia theorem. -/
theorem spectralValuation_integral_iff (x : L) :
    IsIntegral ((NormedField.valuation (K:=K)).valuationSubring) x ↔
      spectralValuation K L x ≤ 1 := by
  let A := (NormedField.valuation (K:=K)).valuationSubring
  let B := (spectralValuation K L).valuationSubring
  constructor
  · intro hx
    have htop : IsIntegral B x := IsIntegral.tower_top (A:=B) hx
    exact (Valuation.valuationSubring.integers (spectralValuation K L)).isIntegral_iff_v_le_one.mp htop
  · intro hx
    let f := A.subtype
    have hm : (minpoly K x).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hc : ∀ i : ℕ, ‖(minpoly K x).coeff i‖ ≤ 1 :=
      (spectralValue_le_one_iff hm).1 hx
    have hmap : minpoly K x ∈ (Polynomial.mapRingHom f).range := by
      rw [Polynomial.mem_map_range]
      intro i
      exact ⟨⟨_,hc i⟩,rfl⟩
    obtain ⟨P,hP⟩ := hmap
    change P.map f = minpoly K x at hP
    refine ⟨P, (Polynomial.monic_of_injective A.subtype_injective (by rw [hP]; exact hm)), ?_⟩
    have hq : Polynomial.eval₂ (algebraMap K L) x (P.map f) = 0 := by
      rw [hP,← Polynomial.aeval_def,minpoly.aeval]
    rw [Polynomial.eval₂_map] at hq
    exact hq

end Generic


section Adic
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Valued
variable (p : HeightOneSpectrum (𝓞 ℚ))

/-- Canonical valuation on the precise algebraic closure used by the native
adic Selmer condition. -/
noncomputable def adicSpectralValuation :
    Valuation (AlgebraicClosure (p.adicCompletion ℚ)) ℝ≥0 :=
  spectralValuation (p.adicCompletion ℚ) (AlgebraicClosure (p.adicCompletion ℚ))

theorem adicSpectralValuation_base_le_one (x : p.adicCompletion ℚ) :
    adicSpectralValuation p (algebraMap (p.adicCompletion ℚ) _ x) ≤ 1 ↔
      Valued.v x ≤ 1 := by
  unfold adicSpectralValuation
  rw [spectralValuation_base]
  change ‖x‖ ≤ 1 ↔ _
  rw [NumberField.FinitePlace.norm_def p]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff ((NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p))

theorem adicSpectralValuation_base_eq_one (x : p.adicCompletion ℚ) :
    adicSpectralValuation p (algebraMap (p.adicCompletion ℚ) _ x) = 1 ↔
      Valued.v x = 1 := by
  unfold adicSpectralValuation
  rw [spectralValuation_base]
  rw [← NNReal.coe_inj]
  change ‖x‖ = 1 ↔ _
  rw [NumberField.FinitePlace.norm_def p]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (Valued.v x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero p) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p).ne'

theorem adicSpectralValuation_gal (σ : Gal(AlgebraicClosure (p.adicCompletion ℚ)/(p.adicCompletion ℚ)))
    (x : AlgebraicClosure (p.adicCompletion ℚ)) :
    adicSpectralValuation p (σ x) = adicSpectralValuation p x :=
  spectralValuation_gal _ _ σ x

/-- The good coefficients, discriminant and multiplier of the original
equation transfer to the canonical spectral valuation. -/
theorem adicSpectralValuation_good_model
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0)
    (hp : p ∉ ATK.BSDEllipticFiniteBadPlaces.badPlaces E n) :
    ATK.BSDEllipticValuationComplement.IntegralCoefficients (adicSpectralValuation p)
      (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))) ∧
    adicSpectralValuation p (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))).Δ = 1 ∧
    IsUnit (n : (adicSpectralValuation p).valuationSubring) := by
  let K := p.adicCompletion ℚ
  let R := p.adicCompletionIntegers ℚ
  let F := AlgebraicClosure K
  obtain ⟨W0,hW,hD,hnunit⟩ :=
    ATK.BSDEllipticLocalValuationModel.original_integral_model_at_good_place E n hn p hp
  have hmodel : W0.baseChange F = E.baseChange F := by
    calc
      W0.baseChange F = (W0.baseChange K).baseChange F := by
        ext <;> simp [WeierstrassCurve.baseChange, ← IsScalarTower.algebraMap_apply]
      _ = E.baseChange F := by rw [hW]; ext <;> simp [WeierstrassCurve.baseChange, ← IsScalarTower.algebraMap_apply]
  have hcoeff (a : R) : adicSpectralValuation p (algebraMap R F a) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply R K F,adicSpectralValuation_base_le_one]
    exact a.property
  refine ⟨?_,?_,?_⟩
  · rw [← hmodel]
    exact ⟨hcoeff W0.a₁,hcoeff W0.a₂,hcoeff W0.a₃,hcoeff W0.a₄,hcoeff W0.a₆⟩
  · rw [← hmodel,WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ,
      IsScalarTower.algebraMap_apply R K F,adicSpectralValuation_base_eq_one]
    exact (adicCompletionIntegers.isUnit_iff_valued_eq_one).1 hD
  · have hunit : Valued.v (algebraMap R K (n:R)) = 1 :=
      (adicCompletionIntegers.isUnit_iff_valued_eq_one (K:=ℚ) (v:=p) (a:=(n:R))).1 hnunit
    have hvn := (adicSpectralValuation_base_eq_one p (algebraMap R K (n:R))).2 hunit
    apply (Valuation.valuationSubring.integers (adicSpectralValuation p)).isUnit_iff_valuation_eq_one.mpr
    change adicSpectralValuation p (n:F)=1
    simpa only [map_natCast] using hvn

end Adic

#print axioms adicSpectralValuation
#print axioms adicSpectralValuation_base_le_one
#print axioms adicSpectralValuation_base_eq_one
#print axioms adicSpectralValuation_gal
#print axioms adicSpectralValuation_good_model

#print axioms spectralValuation
#print axioms spectralValuation_base
#print axioms spectralValuation_gal
#print axioms spectralValuation_base_unit
#print axioms spectralValuation_integral_iff

end ATK.BSDEllipticLocalSpectralValuation
