import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Exact declaration slice from historical source blob
6fea329bd0b1311dbdfe50d75ab6a764c893344f, M-private row 1514.
Original consumer unchanged; only import list narrowed. This records a
branch-local guard, not a proof of a new Navier–Stokes result. -/
namespace MillenniumAudit.G1KAdmissible

structure DegenerateVorticityCertificate where
  y : ℝ
  z : ℝ
  hy : 0 ≤ y
  hz : 0 ≤ z
  gradient_zero_forces_vorticity_zero : z = 0 → y = 0

theorem K0b_degenerate_branch
    (d : DegenerateVorticityCertificate) (hz0 : d.z = 0) :
    d.y = 0 :=
  d.gradient_zero_forces_vorticity_zero hz0

/-- The exact local guard cannot be universally supplied. This is a
counterexample in the original certificate type, not the PDE domain. -/
def nondegenerateCertificate : DegenerateVorticityCertificate where
  y := 1
  z := 1
  hy := by norm_num
  hz := by norm_num
  gradient_zero_forces_vorticity_zero := by norm_num

theorem row1514_not_global :
    ¬ ∀ d : DegenerateVorticityCertificate, d.z = 0 := by
  intro h
  have hh := h nondegenerateCertificate
  norm_num [nondegenerateCertificate] at hh

/-- The branch theorem is applicable precisely when the original guard holds. -/
theorem row1514_consumer_replay (d : DegenerateVorticityCertificate)
    (hz0 : d.z = 0) : d.y = 0 :=
  K0b_degenerate_branch d hz0

end MillenniumAudit.G1KAdmissible
#print axioms MillenniumAudit.G1KAdmissible.K0b_degenerate_branch
#print axioms MillenniumAudit.G1KAdmissible.row1514_not_global
#print axioms MillenniumAudit.G1KAdmissible.row1514_consumer_replay
