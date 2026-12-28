import ATK.BSDEulerE32HasseProducer
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Hasse bound controls reciprocal Euler roots, not roots of the
local polynomial itself. This includes repeated roots at discriminant zero. -/
noncomputable section
namespace ATK.BSDEulerReciprocalRoots

def alpha (a q : ℝ) : ℂ := ⟨a/2, Real.sqrt (4*q-a^2)/2⟩
def beta (a q : ℝ) : ℂ := ⟨a/2, -(Real.sqrt (4*q-a^2)/2)⟩

theorem sum_roots (a q : ℝ) : alpha a q + beta a q = (a : ℂ) := by
  apply Complex.ext <;> simp [alpha,beta] <;> ring

theorem product_roots (a q : ℝ) (h : a^2 ≤ 4*q) :
    alpha a q * beta a q = (q : ℂ) := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*q-a^2 by linarith)
  apply Complex.ext
  · simp [alpha,beta,Complex.mul_re]
    nlinarith
  · simp [alpha,beta,Complex.mul_im] <;> ring

theorem norms_sq (a q : ℝ) (h : a^2 ≤ 4*q) :
    ‖alpha a q‖^2 = q ∧ ‖beta a q‖^2 = q := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*q-a^2 by linarith)
  constructor <;>
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] <;>
    simp [alpha,beta] <;> nlinarith

theorem norms (a q : ℝ) (h : a^2 ≤ 4*q) :
    ‖alpha a q‖ = Real.sqrt q ∧ ‖beta a q‖ = Real.sqrt q := by
  have hh := norms_sq a q h
  constructor
  · exact (Real.sqrt_sq (norm_nonneg (alpha a q))).symm.trans (congrArg Real.sqrt hh.1)
  · exact (Real.sqrt_sq (norm_nonneg (beta a q))).symm.trans (congrArg Real.sqrt hh.2)

theorem local_factorization (a q : ℝ) (h : a^2 ≤ 4*q) (T : ℂ) :
    1-(a:ℂ)*T+(q:ℂ)*T^2 = (1-alpha a q*T)*(1-beta a q*T) := by
  rw [← sum_roots a q,← product_roots a q h]
  ring

theorem polynomial_root_norm (a q : ℝ) (hq : 0 < q) (h : a^2 ≤ 4*q)
    (T : ℂ) (hT : 1-(a:ℂ)*T+(q:ℂ)*T^2=0) :
    ‖T‖ = 1/Real.sqrt q := by
  rw [local_factorization a q h T,mul_eq_zero] at hT
  have hr := norms a q h
  have hq' : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have H : Real.sqrt q * ‖T‖ = 1 := by
    rcases hT with hT | hT
    · have hm : alpha a q*T=1 := (sub_eq_zero.mp hT).symm
      simpa [norm_mul,hr.1] using congrArg norm hm
    · have hm : beta a q*T=1 := (sub_eq_zero.mp hT).symm
      simpa [norm_mul,hr.2] using congrArg norm hm
  apply (eq_div_iff hq'.ne').mpr
  simpa [mul_comm] using H

/-- Actual affine point count for the E32 model feeds the reciprocal-root norm. -/
theorem e32_reciprocal_norms {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h4 : W.a₄ = -1) (h6 : W.a₆ = 0)
    (hchar : ringChar F ≠ 2) :
    let q : ℝ := Fintype.card F
    let a : ℝ := q + 1 - Nat.card W.toAffine.Point
    ‖alpha a q‖ = Real.sqrt q ∧ ‖beta a q‖ = Real.sqrt q := by
  dsimp
  apply norms
  exact_mod_cast ATK.BSDEulerE32.hasse_pontos_full_odd_field W h1 h2 h3 h4 h6 hchar

end ATK.BSDEulerReciprocalRoots
#print axioms ATK.BSDEulerReciprocalRoots.sum_roots
#print axioms ATK.BSDEulerReciprocalRoots.product_roots
#print axioms ATK.BSDEulerReciprocalRoots.norms_sq
#print axioms ATK.BSDEulerReciprocalRoots.norms
#print axioms ATK.BSDEulerReciprocalRoots.local_factorization
#print axioms ATK.BSDEulerReciprocalRoots.polynomial_root_norm

#print axioms ATK.BSDEulerReciprocalRoots.e32_reciprocal_norms
