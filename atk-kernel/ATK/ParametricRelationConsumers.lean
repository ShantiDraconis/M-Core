import ATK.ParametricRelations

/-! Seven native instances of the relation manifold. The same elimination
law is reused; the original objects and predicates are untouched. -/
namespace ATK.ParametricCore
open Filter Topology

namespace RH
/-- Three entirely independent ratio pairs: real coordinate, height and reflection
center. Their internal F values record the projections but NOT their scales. -/
theorem neutral_six_relations (r height center : RatioPair ℝ)
    (ht : height.value≠0) :
    (point r height * complement center (point r height)).im=0 ↔
      center.six.f=2*r.six.f := by
  rw [generalized_product_im,mul_eq_zero,or_iff_right ht,sub_eq_zero]
  rfl
#print axioms neutral_six_relations
end RH

namespace Beal
/-- Rational exponent is not rounded to an integer; this cast transports
the certified rational ratio only. -/
noncomputable def realExponent (q : RatioPair ℚ) : RatioPair ℝ :=
  ⟨(q.numerator:ℝ),(q.denominator:ℝ),by exact_mod_cast q.denominator_ne⟩

theorem realExponent_value (q : RatioPair ℚ) :
    (realExponent q).value=(q.value:ℝ) := by
  simp [realExponent,RatioPair.value,Rat.cast_div]

theorem exponent_six_iff_original (q : RatioPair ℚ) (n : ℕ) :
    (realExponent q).six.f=(n:ℝ) ↔ ExponentRep q n := by
  change (realExponent q).value=(n:ℝ) ↔ _
  rw [realExponent_value]
  unfold ExponentRep
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
#print axioms realExponent_value
#print axioms exponent_six_iff_original
end Beal

namespace NS
open ATK.NSSpectralEnergyWindow ATK.NSFourierBase ATK.NSEnergySafeEntry
open ATK.LigacaoNS (E3)
open ATK.NSPicard ATK.NSEnergia

/-- The oriented exact E residual of the genuine moment/cap system. -/
theorem angular_six_residual_iff {c : ℝ} (hc : 0<c) (v : E3 → C3) :
    (angularRatio hc v).six.e ≤ 0 ↔ momentPower 1 v ≤ angularCap c := by
  have hh := (angularRatio hc v).six_valid
  have hE := hh.2.2.2.1
  have hop := (angularRatio hc v).six_operands
  rw [←hE,hop.1,hop.2.1]
  change momentPower 1 v-angularCap c ≤ 0 ↔ _
  exact sub_nonpos
#print axioms angular_six_residual_iff
end NS

namespace PNP
open ATK.Oraculo

theorem record_six_f
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (n : ℕ) (s : ℝ) (hs : s≠0) :
    (recordRatio A n s hs).six.f=(MCore.Accumulated.lengthRecord A n:ℝ) :=
  recordRatio_value A n s hs

theorem record_six_divergence_iff
    (A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool SATCharacteristic)
    (s : ℕ → ℝ) (hs : ∀ n,s n≠0) :
    Tendsto (fun n => (recordRatio A n (s n) (hs n)).six.f) atTop atTop ↔
      Tendsto (MCore.Accumulated.lengthRecord A) atTop atTop :=
  recordRatio_divergence_iff A s hs
#print axioms record_six_f
#print axioms record_six_divergence_iff
end PNP

namespace BSD
open ATK.BSDRefinedFiniteForced ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base

/-- Difference E is the exact signed arithmetic-analytic cross-product. -/
theorem refined_six_residual_iff {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (Lc : LFunctionContinued E) :
    (refinedRatio hE Lc).six.e=0 ↔
    (coefLider Lc).re*(ordemTorsao E:ℝ)^2=realArithmeticProduct E := by
  have hh := (refinedRatio hE Lc).six_valid
  have hop := (refinedRatio hE Lc).six_operands
  rw [←hh.2.2.2.1,sub_eq_zero,hop.1,hop.2.1]
  change realArithmeticProduct E=(coefLider Lc).re*(ordemTorsao E:ℝ)^2 ↔ _
  exact eq_comm
#print axioms refined_six_residual_iff
end BSD

namespace Hodge
open ATK.HodgeOfficialResidual ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.Conditional.Hodge

/-- All faithful quotient coordinates are retained, one relation tuple
per coordinate; we do not turn the Hodge class into one scalar. -/
theorem six_coordinate_iff_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : H2p (C.an V) p)
    (s : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p) → ℝ)
    (hs : ∀ i, s i≠0) :
    (∀ i, (RatioPair.lift
      (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i : ℝ)
      (s i) (hs i)).six.f=0) ↔
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z=a := by
  rw [←scaled_coordinate_iff_algebraic hC V p a (fun _ => (1:ℚ)) (fun _ => one_ne_zero)]
  constructor
  · intro h i
    have hv := h i
    change (RatioPair.lift _ _ _).value=0 at hv
    rw [RatioPair.value_lift] at hv
    rw [RatioPair.value_lift]
    exact Rat.cast_eq_zero.mp hv
  · intro h i
    have hv := h i
    rw [RatioPair.value_lift] at hv
    change (RatioPair.lift _ _ _).value=0
    rw [RatioPair.value_lift,hv]
    simp
#print axioms six_coordinate_iff_algebraic
end Hodge

namespace YM
open ATK.WilsonTransferPositive ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance relationMS : MeasurableSpace (SU N) := borel _

theorem doeblin_six_budget_iff {a beta B : ℝ} (ha : 0<a) :
    Real.exp (-B) ≤ (doeblinRatio (d:=d) (L:=L) (N:=N) ha beta).six.f ↔
      physicalDoeblinBudget d L N a beta ≤ B :=
  doeblin_ratio_budget_iff (d:=d) (L:=L) (N:=N) ha
#print axioms doeblin_six_budget_iff
end YM
end ATK.ParametricCore
