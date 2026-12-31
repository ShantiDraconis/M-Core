import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import ATK.RiemannContractiveDisk537

open Metric Set Complex
open scoped NNReal
namespace ATK.RiemannCauchySecant538

/-- A moving Cauchy disk of radius R-h lies in the original closed disk. -/
theorem moving_disk_subset {c z : ℂ} {R h : ℝ} (hz : z ∈ closedBall c h) :
    closedBall z (R-h) ⊆ closedBall c R := by
  intro w hw
  apply mem_closedBall.mpr
  have ht := dist_triangle w z c
  have h1 := mem_closedBall.mp hw
  have h2 := mem_closedBall.mp hz
  linarith

/-- The actual second derivative is bounded throughout the smaller disk by Cauchy's estimate. -/
theorem second_derivative_bound (f : ℂ → ℂ) (c : ℂ) {R h M : ℝ} (hh : h < R)
    (hana : ∀ z ∈ closedBall c R, AnalyticAt ℂ f z)
    (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall c h) :
    ‖deriv (deriv f) z‖ ≤ 2*M/(R-h)^2 := by
  have hsub := moving_disk_subset (R := R) hz
  have hd : DifferentiableOn ℂ f (closedBall c R) := fun w hw => (hana w hw).differentiableAt.differentiableWithinAt
  have hdc := hd.diffContOnCl_ball hsub
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) 2 (sub_pos.mpr hh) hdc
    (fun w hw => hM w (hsub (sphere_subset_closedBall hw)))
  simpa [iteratedDeriv_succ, Nat.factorial] using hc

/-- Cauchy control yields a Lipschitz bound for the true derivative on the inner disk. -/
theorem derivative_variation (f : ℂ → ℂ) (c : ℂ) {R h M : ℝ} (hh : h < R)
    (hana : ∀ z ∈ closedBall c R, AnalyticAt ℂ f z)
    (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    {z w : ℂ} (hz : z ∈ closedBall c h) (hw : w ∈ closedBall c h) :
    ‖deriv f z - deriv f w‖ ≤ (2*M/(R-h)^2)*‖z-w‖ := by
  have hsub : closedBall c h ⊆ closedBall c R := closedBall_subset_closedBall hh.le
  have hd : ∀ x ∈ closedBall c h, DifferentiableAt ℂ (deriv f) x :=
    fun x hx => (hana x (hsub hx)).deriv.differentiableAt
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd
    (fun x hx => second_derivative_bound f c hh hana hM hx) (convex_closedBall c h) hw hz

/-- Exact secant does not assume a point root nor numerical derivative evaluation. -/
noncomputable def secant (f : ℂ → ℂ) (c : ℂ) (h : ℝ) : ℂ :=
    (f (c + (h : ℂ)) - f c)/(h : ℂ)

/-- Bound the error of the actual secant using Cauchy and a mean-value argument.
No complex mean-value equality is presumed. -/
theorem secant_error (f : ℂ → ℂ) (c : ℂ) {R h M : ℝ} (hpos : 0 < h) (hh : h < R)
    (hM0 : 0 ≤ M)
    (hana : ∀ z ∈ closedBall c R, AnalyticAt ℂ f z)
    (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ‖secant f c h - deriv f c‖ ≤ (2*M/(R-h)^2)*h := by
  let D : ℝ := 2*M/(R-h)^2
  let G : ℂ → ℂ := fun z => f z - deriv f c * (z-c)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcenter : c ∈ closedBall c h := mem_closedBall_self hpos.le
  have hpoint : c+(h:ℂ) ∈ closedBall c h := by
    rw [mem_closedBall_iff_norm, show c+(h:ℂ)-c = (h:ℂ) by ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hs : closedBall c h ⊆ closedBall c R := closedBall_subset_closedBall hh.le
  have hg : ∀ z ∈ closedBall c h, HasDerivAt G (deriv f z-deriv f c) z := by
    intro z hz
    convert (hana z (hs hz)).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id z).sub_const c).const_mul (deriv f c)) using 1 <;> simp [G] <;> rfl
  have hb : ∀ z ∈ closedBall c h, ‖deriv G z‖ ≤ D*h := by
    intro z hz
    rw [(hg z hz).deriv]
    exact (derivative_variation f c hh hana hM hz hcenter).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hD)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hg z hz).differentiableAt)
    hb (convex_closedBall c h) hcenter hpoint
  rw [show c+(h:ℂ)-c = (h:ℂ) by ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hm
  have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : secant f c h - deriv f c = (G (c+(h:ℂ))-G c)/(h:ℂ) := by
    dsimp [secant,G]; field_simp; ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hm

end ATK.RiemannCauchySecant538
#print axioms ATK.RiemannCauchySecant538.moving_disk_subset
#print axioms ATK.RiemannCauchySecant538.second_derivative_bound
#print axioms ATK.RiemannCauchySecant538.derivative_variation
#print axioms ATK.RiemannCauchySecant538.secant_error

namespace ATK.RiemannCauchySecant538
open ATK.RiemannContractiveDisk537

/-- Three elementary function enclosures replace the previous derivative enclosure.
The outer bound is on the actual zeta function, the secant is the exact finite difference,
and the center residual is not rounded to zero. -/
theorem zeta_root_of_three_enclosures (c : ℂ) {R h r M L E : ℝ} (k : ℝ≥0)
    (hre : c.re = 1/2) (hR : R < 1/2) (hr : 0 < r) (hrh : r ≤ h) (hh : h < R)
    (hM0 : 0 ≤ M) (hL0 : 0 < L) (hE0 : 0 ≤ E) (hk : k < 1)
    (hM : ∀ z ∈ closedBall c R, ‖riemannZeta z‖ ≤ M)
    (hL : L ≤ ‖secant riemannZeta c h‖) (hE : ‖riemannZeta c‖ ≤ E)
    (hK : (2*M/(R-h)^2)*(h+r) ≤ (k : ℝ)*L)
    (hC : E/L + (k : ℝ)*r < r) :
    ∃! z : ℂ, z ∈ closedBall c r ∧ riemannZeta z = 0 ∧ z.re = 1/2 := by
  let A := secant riemannZeta c h
  let D : ℝ := 2*M/(R-h)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hhp : 0 < h := hr.trans_le hrh
  have hrsmall : r < 1/2 := (hrh.trans_lt hh).trans hR
  have hApos : 0 < ‖A‖ := hL0.trans_le hL
  have hA : A ≠ 0 := norm_pos_iff.mp hApos
  have hcenter : c ∈ closedBall c h := mem_closedBall_self hhp.le
  have hana : ∀ z ∈ closedBall c R, AnalyticAt ℂ riemannZeta z := by
    intro z hz
    have hne : z ≠ 1 := by
      intro e; have h := (disk_in_strip hre hR hz).2
      rw [e, Complex.one_re] at h; exact (lt_irrefl 1) h
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · exact fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hne
  have hsec : ‖A - deriv riemannZeta c‖ ≤ D*h :=
    secant_error riemannZeta c hhp hh hM0 hana hM
  have hb : ∀ z ∈ closedBall c r, ‖1 - deriv riemannZeta z / A‖ ≤ (k : ℝ) := by
    intro z hz
    have hzh := closedBall_subset_closedBall hrh hz
    have hvar : ‖deriv riemannZeta c - deriv riemannZeta z‖ ≤ D*r := by
      rw [norm_sub_rev]
      exact (derivative_variation riemannZeta c hh hana hM hzh hcenter).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hD)
    have hnum : ‖A - deriv riemannZeta z‖ ≤ D*(h+r) := by
      calc
        ‖A - deriv riemannZeta z‖ ≤ ‖A - deriv riemannZeta c‖ + ‖deriv riemannZeta c - deriv riemannZeta z‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ D*h+D*r := add_le_add hsec hvar
        _ = D*(h+r) := by ring
    rw [show 1 - deriv riemannZeta z / A = (A - deriv riemannZeta z)/A by field_simp, norm_div]
    exact (div_le_iff₀ hApos).mpr ((hnum.trans hK).trans (mul_le_mul_of_nonneg_left hL k.coe_nonneg))
  have hc : ‖riemannZeta c/A‖ + (k : ℝ)*r < r := by
    rw [norm_div]
    have hratio : ‖riemannZeta c‖/‖A‖ ≤ E/L := by
      exact (div_le_div_of_nonneg_right hE hApos.le).trans (div_le_div_of_nonneg_left hE0 hL0 hL)
    linarith
  exact zeta_disk_root_on_line c A r k hre hr hrsmall hA hk hb hc

end ATK.RiemannCauchySecant538
#print axioms ATK.RiemannCauchySecant538.zeta_root_of_three_enclosures
