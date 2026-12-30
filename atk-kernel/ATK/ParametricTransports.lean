import ATK.ParametricCore
import ATK.ForaDaLinha
import ATK.BealResidual
import ATK.Oraculo.Folhas20261229
import ATK.HodgeOfficialResidual
import ATK.WilsonUniformBudget

/-! Seven direct adapters onto the already used mathematical objects.
No extra independent assumption is introduced by changing coordinates.
The parameterized reflection is only the Riemann reflection on E/F=1.
No solution is claimed by an equality of representations. -/
namespace ATK.ParametricCore
open Filter Topology

namespace RH
open ATK.ForaDaLinha

noncomputable def point (r height : RatioPair ℝ) : ℂ :=
  ratioPoint r.numerator r.denominator height.value

noncomputable def complement (center : RatioPair ℝ) (s : ℂ) : ℂ :=
  (center.value : ℂ)-s

theorem reflection_original (center : RatioPair ℝ) (s : ℂ)
    (hc : center.value=1) : complement center s=1-s := by
  simp [complement,hc]

theorem generalized_product_im (r height center : RatioPair ℝ) :
    (point r height * complement center (point r height)).im =
      height.value*(center.value-2*r.value) := by
  unfold point complement ratioPoint RatioPair.value
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_ofScientific]
  ring

theorem generalized_product_real (r height center : RatioPair ℝ) :
    (point r height * complement center (point r height)).re =
      r.value*(center.value-r.value)+height.value^2 := by
  unfold point complement ratioPoint RatioPair.value
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- No fixed 1/2 is used: zero imaginary part of this product gives the
cross relation for the three independent ratio pairs. This is a statement
about the product, not a theorem about all zeros of zeta. -/
theorem generalized_product_neutral_iff (r height center : RatioPair ℝ)
    (ht : height.value≠0) :
    (point r height * complement center (point r height)).im=0 ↔
      center.numerator*r.denominator=2*r.numerator*center.denominator := by
  rw [generalized_product_im, mul_eq_zero, or_iff_right ht, sub_eq_zero]
  unfold RatioPair.value
  constructor
  · intro h
    field_simp [r.denominator_ne,center.denominator_ne] at h
    linear_combination h
  · intro h
    field_simp [r.denominator_ne,center.denominator_ne]
    linear_combination h

/-- All of the different numerator/denominator lifts give the same complex
point, with the provenance retained in the pair before projecting. -/
theorem point_scale_invariant (r height : RatioPair ℝ) (l m : ℝ)
    (hl : l≠0) (hm : m≠0) :
    point (r.scale l hl) (height.scale m hm)=point r height := by
  apply Complex.ext
  · change (r.scale l hl).value=r.value
    exact RatioPair.value_scale r l hl
  · change (height.scale m hm).value=height.value
    exact RatioPair.value_scale height m hm

#print axioms generalized_product_real
#print axioms generalized_product_neutral_iff
#print axioms point_scale_invariant

/-- Independent height E/F as well as independent real A/B. Both scales
are explicitly retained, and the original negative witness is unchanged. -/
def OffLine (r height : RatioPair ℝ) : Prop :=
  RatioOffLine r.numerator r.denominator height.value

theorem not_RH_iff_two_ratios :
    ¬ RiemannHypothesis ↔ ∃ r height : RatioPair ℝ, OffLine r height := by
  rw [not_RH_iff_ratioOffLine]
  constructor
  · rintro ⟨A,B,t,h⟩
    refine ⟨⟨A,B,h.1⟩,RatioPair.lift t 1 one_ne_zero,?_⟩
    simpa [OffLine,RatioPair.value_lift] using h
  · rintro ⟨r,height,h⟩
    exact ⟨r.numerator,r.denominator,height.value,h⟩

#print axioms reflection_original
#print axioms generalized_product_im
#print axioms not_RH_iff_two_ratios
end RH

namespace Beal
/-- A fractional lift of an exponent recovers the original arithmetic only
when its rational projection is a natural exponent. -/
def ExponentRep (q : RatioPair ℚ) (n : ℕ) : Prop := q.value=(n:ℚ)

theorem exponentRep_iff_cross (q : RatioPair ℚ) (n : ℕ) :
    ExponentRep q n ↔ q.numerator=(n:ℚ)*q.denominator :=
  q.zero_residual_iff _

theorem exponentRep_unique (q : RatioPair ℚ) (m n : ℕ)
    (hm : ExponentRep q m) (hn : ExponentRep q n) : m=n := by
  have h : (m:ℚ)=(n:ℚ) := hm.symm.trans hn
  exact_mod_cast h

theorem exponentRep_exists (n : ℕ) (scale : ℚ) (h : scale≠0) :
    ExponentRep (RatioPair.lift (n:ℚ) scale h) n :=
  RatioPair.value_lift _ _ _

/-- Integer gap gives a finite exact exclusion test, not an exhaustion
of all exponent signatures. -/
theorem dio_residual_exact (x y z p q r : ℕ) :
    |(x^p:ℤ)+(y^q:ℤ)-(z^r:ℤ)| < 1 ↔ x^p+y^q=z^r := by
  constructor
  · intro h
    have hz := integer_exact_zero _ h
    have he : (x^p:ℤ)+(y^q:ℤ)=(z^r:ℤ) := sub_eq_zero.mp hz
    exact_mod_cast he
  · intro h
    have he : (x^p:ℤ)+(y^q:ℤ)=(z^r:ℤ) := by exact_mod_cast h
    rw [he,sub_self,abs_zero]
    decide

#print axioms exponentRep_iff_cross
#print axioms exponentRep_unique
#print axioms exponentRep_exists
#print axioms dio_residual_exact
end Beal

namespace NS
open ATK.NSSpectralEnergyWindow ATK.NSFourierBase ATK.NSEnergySafeEntry
open ATK.LigacaoNS (E3)
open ATK.NSPicard ATK.NSEnergia

/-- The denominator is positive by the existing genuine angular cap theorem,
not a new unknown hypothesis. -/
noncomputable def angularRatio {c : ℝ} (hc : 0<c) (v : E3 → C3) : RatioPair ℝ :=
  ⟨momentPower 1 v,angularCap c,(angularCap_pos hc).ne'⟩

theorem cap_iff_ratio {c : ℝ} (hc : 0<c) (v : E3 → C3) :
    (angularRatio hc v).value ≤ 1 ↔ momentPower 1 v ≤ angularCap c := by
  change momentPower 1 v / angularCap c ≤ 1 ↔ _
  rw [div_le_iff₀ (angularCap_pos hc),one_mul]

theorem supercritical_iff_ratio {c : ℝ} (hc : 0<c) (v : E3 → C3) :
    1 < (angularRatio hc v).value ↔ angularCap c < momentPower 1 v := by
  rw [←not_le,cap_iff_ratio hc v,not_le]

#print axioms cap_iff_ratio
#print axioms supercritical_iff_ratio
end NS

namespace PNP
open ATK.Oraculo

/-- Every allowed scale gives the same *actual* record, including its
divergence. The polynomial machine and quantifier order are untouched. -/
noncomputable def recordRatio
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (n : ℕ) (scale : ℝ) (hs : scale ≠ 0) : RatioPair ℝ :=
  RatioPair.lift (MCore.Accumulated.lengthRecord A n : ℝ) scale hs

theorem recordRatio_value
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (n : ℕ) (scale : ℝ) (hs : scale ≠ 0) :
    (recordRatio A n scale hs).value = (MCore.Accumulated.lengthRecord A n : ℝ) :=
  RatioPair.value_lift _ _ _

theorem recordRatio_divergence_iff
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (scale : ℕ → ℝ) (hs : ∀ n, scale n≠0) :
    Tendsto (fun n => (recordRatio A n (scale n) (hs n)).value) atTop atTop ↔
      Tendsto (MCore.Accumulated.lengthRecord A) atTop atTop := by
  simp only [recordRatio_value]
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp h (b:ℝ)] with n hn
    exact_mod_cast hn
  · intro h
    exact tendsto_natCast_atTop_atTop.comp h

#print axioms recordRatio_value
#print axioms recordRatio_divergence_iff
end PNP

namespace BSD
open ATK.BSDRefinedFiniteForced ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base

/-- Use the proven nonzero analytic product as denominator. This avoids the
unproved nonvanishing of the arithmetic product and eliminates that guard. -/
noncomputable def refinedRatio {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (Lc : LFunctionContinued E) : RatioPair ℝ :=
  ⟨realArithmeticProduct E,(coefLider Lc).re*(ordemTorsao E:ℝ)^2,
    real_crossProduct_nonzero hE Lc⟩

theorem refined_ratio_iff_cross {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (Lc : LFunctionContinued E) :
    (refinedRatio hE Lc).value=1 ↔
    (coefLider Lc).re*(ordemTorsao E:ℝ)^2=realArithmeticProduct E := by
  rw [RatioPair.zero_residual_iff]
  change realArithmeticProduct E=1*((coefLider Lc).re*(ordemTorsao E:ℝ)^2) ↔ _
  rw [one_mul,eq_comm]

#print axioms refined_ratio_iff_cross
end BSD

namespace Hodge
open ATK.HodgeOfficialResidual ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.Conditional.Hodge

/-- Independent scales in every faithful rational quotient coordinate. -/
theorem scaled_coordinate_iff_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : H2p (C.an V) p)
    (scale : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p) → ℚ)
    (hs : ∀ i, scale i≠0) :
    (∀ i, (RatioPair.lift
      (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i)
      (scale i) (hs i)).value=0) ↔
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z=a := by
  simp only [RatioPair.value_lift]
  rw [←pointResidual_eq_zero_iff hC V p a]
  constructor
  · intro h
    apply (Module.Basis.ofVectorSpace ℚ (PointResidual C V p)).repr.injective
    apply Finsupp.ext
    intro i
    simpa [rationalCoordinate] using h i
  · intro h i
    simp [h,rationalCoordinate]

#print axioms scaled_coordinate_iff_algebraic
end Hodge

namespace YM
open ATK.WilsonTransferPositive ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance paramMS : MeasurableSpace (SU N) := borel _

/-- The genuine finite Wilson certificate, with physical spacing retained. -/
noncomputable def doeblinRatio {a : ℝ} (ha : 0<a) (beta : ℝ) : RatioPair ℝ :=
  ⟨doeblinConstant (d:=d) (L:=L) (N:=N) beta,a,ha.ne'⟩

theorem doeblin_ratio_budget_iff {a beta B : ℝ} (ha : 0<a) :
    Real.exp (-B) ≤ (doeblinRatio (d:=d) (L:=L) (N:=N) ha beta).value ↔
      physicalDoeblinBudget d L N a beta ≤ B :=
  physicalDoeblin_budget_iff (d:=d) (L:=L) (N:=N) ha

#print axioms doeblin_ratio_budget_iff
end YM
end ATK.ParametricCore
