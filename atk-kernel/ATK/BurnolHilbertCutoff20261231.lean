import ATK.BurnolLaplaceJetGram20261231
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
namespace ATK.BurnolHilbertCutoff

/-- Cutoff-normalized monomial jet on a positive interval. The scale L
can be log N in a later faithful co-Poisson construction. -/
noncomputable def logJet (L : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (x/L)^i / Real.sqrt L

/-- The cutoff model and exponentially damped model have different Gram
blocks. The former is exactly the Hilbert matrix for every pair of
orders, with no regulator limit assumed. -/
theorem logJet_gram {L : ℝ} (hL : 0<L) (i j : ℕ) :
    ∫ x in (0:ℝ)..L, logJet L i x * logJet L j x =
      1 / ((i+j+1:ℕ):ℝ) := by
  have hs : (Real.sqrt L)^2=L := Real.sq_sqrt hL.le
  have hn : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hEq : (fun x : ℝ => logJet L i x * logJet L j x) =
      fun x => (L^(i+j+1))⁻¹ * x^(i+j) := by
    funext x
    unfold logJet
    rw [div_pow,div_pow,pow_succ,pow_add]
    field_simp [hL.ne',hn]
    rw [hs]
    ring
  rw [hEq,intervalIntegral.integral_const_mul,integral_pow]
  simp [zero_pow (by omega : i+j+1≠0)]
  field_simp [hL.ne']

/-- Two-by-two Hilbert block: the solution of H c=e_0 has c=(4,-6),
so its first energy coefficient is 4=m² for multiplicity m=2.
This is a finite exact calculation, not the general Burnol bound. -/
theorem hilbert_two_inverse_column (a b : ℝ)
    (h₀ : a+b/2=1) (h₁ : a/2+b/3=0) : a=4 ∧ b = -6 := by
  constructor <;> linarith

theorem hilbert_two_minimizer_energy :
    ∫ x in (0:ℝ)..1, (4-6*x)^2 = 4 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ => (16:ℝ)) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ => 48*x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => 36*x^2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [show (fun x : ℝ => (4-6*x)^2) =
      fun x => ((16:ℝ)-48*x)+36*x^2 by funext x; ring]
  rw [intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  rw [← show (fun x : ℝ => x^1)=(fun x => x) by funext x; simp, integral_pow,integral_pow]
  norm_num

/-- Refutation of treating distinct derivative orders at the SAME height
as asymptotically orthogonal in the damped kernel. -/
theorem same_height_not_ortho {ε : ℝ} (hε : 0<ε) (γ : ℝ) :
    ATK.BurnolLaplaceJetGram.gram ε γ γ 0 1 = 1 := by
  rw [ATK.BurnolLaplaceJetGram.gram_same_height hε]
  norm_num

#print axioms logJet_gram
#print axioms hilbert_two_inverse_column
#print axioms hilbert_two_minimizer_energy
#print axioms same_height_not_ortho
end ATK.BurnolHilbertCutoff
