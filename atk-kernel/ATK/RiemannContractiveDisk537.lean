import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import ATK.ZetaSimetria

open Metric Set Complex
open scoped NNReal
namespace ATK.RiemannContractiveDisk537

/-- A certified derivative ball and center residual give a unique root of a complex function.
The hypotheses are obligations for an interval-arithmetic implementation, not assumed zeta facts. -/
theorem unique_root_of_contracting_newton (f : ℂ → ℂ) (c A : ℂ) (r : ℝ) (k : ℝ≥0)
    (hr : 0 < r) (hA : A ≠ 0) (hk : k < 1)
    (hd : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall c r, ‖1 - deriv f z / A‖ ≤ (k : ℝ))
    (hc : ‖f c / A‖ + (k : ℝ) * r < r) :
    ∃! z : ℂ, z ∈ closedBall c r ∧ f z = 0 := by
  let T : ℂ → ℂ := fun z => z - f z / A
  have hcenter : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hderiv : ∀ z ∈ closedBall c r, HasDerivAt T (1 - deriv f z / A) z := by
    intro z hz
    exact (hasDerivAt_id z).sub ((hd z hz).hasDerivAt.div_const A)
  have hlip : LipschitzOnWith k T (closedBall c r) := by
    apply (convex_closedBall c r).lipschitzOnWith_of_nnnorm_deriv_le
    · exact fun z hz => (hderiv z hz).differentiableAt
    · intro z hz
      exact_mod_cast (show ‖deriv T z‖ ≤ (k : ℝ) by rw [(hderiv z hz).deriv]; exact hb z hz)
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro z hz
    apply mem_closedBall.mpr
    calc
      dist (T z) c ≤ dist (T z) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (k : ℝ) * r + ‖f c / A‖ := by
        have hl := hlip.dist_le_mul z hz c hcenter
        have hd' : dist (T c) c = ‖f c / A‖ := by
          rw [dist_eq_norm]; dsimp [T]
          rw [show c - f c / A - c = -(f c / A) by ring, norm_neg]
        rw [hd']
        have hh := hl.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) k.coe_nonneg)
        linarith
      _ ≤ r := by linarith
  have hcon : ContractingWith k (hmaps.restrict T _ _) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hlip.dist_le_mul x.1 x.2 y.1 y.2
  have hcomplete : IsComplete (closedBall c r) := isClosed_closedBall.isComplete
  obtain ⟨z, hz, hfix, -, -⟩ := hcon.exists_fixedPoint' hcomplete hmaps hcenter (edist_ne_top _ _)
  have hzero : f z = 0 := by
    change z - f z / A = z at hfix
    have hh : f z / A = 0 := by linear_combination -hfix
    exact (div_eq_zero_iff.mp hh).resolve_right hA
  refine ⟨z, ⟨hz,hzero⟩, ?_⟩
  intro w hw
  have hTw : T w = w := by simp [T, hw.2]
  have hTz : T z = z := by simp [T, hzero]
  have ht := hlip.dist_le_mul w hw.1 z hz
  rw [hTw,hTz] at ht
  have hkr : (k : ℝ) < 1 := by exact_mod_cast hk
  have hdist : dist w z = 0 := by
    by_contra hh
    have hp : 0 < dist w z := lt_of_le_of_ne dist_nonneg (Ne.symm hh)
    exact (not_lt_of_ge ht) (mul_lt_of_lt_one_left hp hkr)
  exact dist_eq_zero.mp hdist

end ATK.RiemannContractiveDisk537
#print axioms ATK.RiemannContractiveDisk537.unique_root_of_contracting_newton

namespace ATK.RiemannContractiveDisk537
open ATK.ZetaSimetria

/-- A root in a disk with center on the line and radius < 1/2 lies in the original zeta strip. -/
theorem disk_in_strip {c z : ℂ} {r : ℝ} (hre : c.re = 1/2) (hr : r < 1/2)
    (hz : z ∈ closedBall c r) : 0 < z.re ∧ z.re < 1 := by
  have hn := (Complex.abs_re_le_norm (z - c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_re, hre, abs_le] at hn
  constructor <;> linarith [hn.1, hn.2]

/-- Reflection across the critical line preserves a disk centered on that line. -/
theorem torcao_mem_disk {c z : ℂ} {r : ℝ} (hre : c.re = 1/2) (hz : z ∈ closedBall c r) :
    torcao z ∈ closedBall c r := by
  have he : torcao z - c = -((starRingEnd ℂ) (z - c)) := by
    apply Complex.ext <;> simp [torcao, hre] <;> ring
  rw [mem_closedBall_iff_norm, he, norm_neg]
  rw [show ‖(starRingEnd ℂ) (z-c)‖ = ‖z-c‖ by exact Complex.norm_conj _]
  exact mem_closedBall_iff_norm.mp hz

/-- Existence and uniqueness force the actual zeta root onto the line; this is not an assumed RH. -/
theorem zeta_disk_root_on_line (c A : ℂ) (r : ℝ) (k : ℝ≥0)
    (hre : c.re = 1/2) (hr : 0 < r) (hrsmall : r < 1/2) (hA : A ≠ 0) (hk : k < 1)
    (hb : ∀ z ∈ closedBall c r, ‖1 - deriv riemannZeta z / A‖ ≤ (k : ℝ))
    (hc : ‖riemannZeta c / A‖ + (k : ℝ)*r < r) :
    ∃! z : ℂ, z ∈ closedBall c r ∧ riemannZeta z = 0 ∧ z.re = 1/2 := by
  have hdiff : ∀ z ∈ closedBall c r, DifferentiableAt ℂ riemannZeta z := by
    intro z hz
    apply differentiableAt_riemannZeta
    intro h
    have hs := (disk_in_strip hre hrsmall hz).2
    rw [h, Complex.one_re] at hs
    exact (lt_irrefl 1) hs
  obtain ⟨z, hz, hu⟩ := unique_root_of_contracting_newton riemannZeta c A r k hr hA hk hdiff hb hc
  have hsz : z ∈ Z := ⟨hz.2, disk_in_strip hre hrsmall hz.1⟩
  have hf : torcao z = z := hu (torcao z) ⟨torcao_mem_disk hre hz.1, (torcao_mem_Z hsz).1⟩
  exact ⟨z, ⟨hz.1, hz.2, (torcao_fixo_iff z).mp hf⟩, fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩

/-- Certified disk center bounds give original window membership. -/
theorem height_of_disk {z c : ℂ} {r a b : ℝ} (hz : z ∈ closedBall c r)
    (ha : a < c.im-r) (hb : c.im+r ≤ b) : a < z.im ∧ z.im ≤ b := by
  have hh := (Complex.abs_im_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_im, abs_le] at hh
  constructor <;> linarith [hh.1,hh.2]

/-- Two ordinate-separated closed disks are disjoint, without a rounding hypothesis. -/
theorem distinct_of_separated_height {z w c d : ℂ} {r : ℝ}
    (hz : z ∈ closedBall c r) (hw : w ∈ closedBall d r)
    (hsep : 2*r < |c.im-d.im|) : z ≠ w := by
  intro he
  subst w
  have hc := (Complex.abs_im_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  have hd := (Complex.abs_im_le_norm (z-d)).trans (mem_closedBall_iff_norm.mp hw)
  rw [Complex.sub_im, abs_le] at hc hd
  have hle : |c.im-d.im| ≤ 2*r := abs_le.mpr (by constructor <;> linarith [hc.1,hc.2,hd.1,hd.2])
  exact (not_lt_of_ge hle) hsep

end ATK.RiemannContractiveDisk537
#print axioms ATK.RiemannContractiveDisk537.disk_in_strip
#print axioms ATK.RiemannContractiveDisk537.torcao_mem_disk
#print axioms ATK.RiemannContractiveDisk537.zeta_disk_root_on_line
#print axioms ATK.RiemannContractiveDisk537.height_of_disk
#print axioms ATK.RiemannContractiveDisk537.distinct_of_separated_height

namespace ATK.RiemannContractiveDisk537
/-- Derivative nonvanishing: the same contraction certificate proves simplicity at every root in the disk. -/
theorem derivative_nonzero_of_contraction {z A : ℂ} {k : ℝ≥0} (hk : k < 1)
    (hb : ‖1 - deriv riemannZeta z / A‖ ≤ (k : ℝ)) : deriv riemannZeta z ≠ 0 := by
  intro h
  rw [h, zero_div, sub_zero, norm_one] at hb
  exact (not_le_of_gt (show (k : ℝ) < 1 by exact_mod_cast hk)) hb
end ATK.RiemannContractiveDisk537
#print axioms ATK.RiemannContractiveDisk537.derivative_nonzero_of_contraction
