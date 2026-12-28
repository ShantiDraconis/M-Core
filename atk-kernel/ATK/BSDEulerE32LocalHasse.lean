import ATK.BSDEulerE32MinimalHasse
import ATK.BSDEulerSpectralEquivalence
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-! Connect the genuine Mathlib localPolynomial to the certified E32
point-count estimate through its minimal model. The integral model,
good reduction and residual coefficients remain explicit hypotheses. -/
noncomputable section
open Finset Polynomial WeierstrassCurve
namespace ATK.BSDEulerE32
open ATK.BSDEulerReciprocalRoots

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]

def localQ : ℤ := Nat.card (IsLocalRing.ResidueField R)
def localA (W : WeierstrassCurve K) : ℤ :=
  localQ R + 1 - Nat.card ((W.minimal R).reduction R).toAffine.Point

theorem localPolynomial_good (W : WeierstrassCurve K)
    (hgood : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R = 1 - Polynomial.C (localA R W) * X +
      Polynomial.C (localQ R) * X^2 := by
  unfold WeierstrassCurve.localPolynomial localA localQ
  rw [if_pos hgood]

theorem local_hasse_reciprocal_factorization (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsUnit (integralModel R W).Δ) (hgood : (W.minimal R).HasGoodReduction R)
    (hchar : ringChar (IsLocalRing.ResidueField R) ≠ 2)
    (h1 : ((integralModel R W).map (IsLocalRing.residue R)).a₁ = 0)
    (h2 : ((integralModel R W).map (IsLocalRing.residue R)).a₂ = 0)
    (h3 : ((integralModel R W).map (IsLocalRing.residue R)).a₃ = 0)
    (h4 : ((integralModel R W).map (IsLocalRing.residue R)).a₄ = -1)
    (h6 : ((integralModel R W).map (IsLocalRing.residue R)).a₆ = 0) :
    let a : ℝ := localA R W
    let q : ℝ := localQ R
    ‖alpha a q‖ = Real.sqrt q ∧ ‖beta a q‖ = Real.sqrt q ∧
    ∀ T : ℂ, ((W.localPolynomial R).map (Int.castRingHom ℂ)).eval T =
      (1-alpha a q*T)*(1-beta a q*T) := by
  dsimp only
  have hInt : (localA R W)^2 ≤ 4*localQ R := by
    exact ATK.BSDEulerE32MinimalHasse.minimal_trace_hasse R W hΔ hgood hchar h1 h2 h3 h4 h6
  have hRe : ((localA R W : ℤ):ℝ)^2 ≤ 4*((localQ R : ℤ):ℝ) := by exact_mod_cast hInt
  refine ⟨(norms _ _ hRe).1,(norms _ _ hRe).2,?_⟩
  intro T
  rw [localPolynomial_good R W hgood]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  push_cast
  exact local_factorization _ _ hRe T

end ATK.BSDEulerE32
#print axioms ATK.BSDEulerE32.localPolynomial_good
#print axioms ATK.BSDEulerE32.local_hasse_reciprocal_factorization
