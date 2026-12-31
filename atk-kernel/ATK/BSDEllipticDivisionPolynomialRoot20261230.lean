import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace ATK.BSDEllipticDivisionPolynomialRoot
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The x-coordinate division equation has exact degree n².
Connecting this polynomial root to an actual n-division point requires the
multiplication formula and denominator/nonsingularity transport. -/
theorem division_equation_degree (E : WeierstrassCurve K) (n : ℤ) (hn : n≠0) (x : K) :
    (E.Φ n - C x * E.ΨSq n).natDegree = n.natAbs^2 := by
  have hncast : (n:K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnpos : 0 < n.natAbs^2 := pow_pos (Int.natAbs_pos.mpr hn) _
  have hb : (C x * E.ΨSq n).natDegree ≤ n.natAbs^2-1 :=
    (natDegree_C_mul_le _ _).trans_eq (E.natDegree_ΨSq hncast)
  have hlt : (C x * E.ΨSq n).natDegree < (E.Φ n).natDegree := by
    rw [E.natDegree_Φ]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt,E.natDegree_Φ]

theorem division_equation_has_root (E : WeierstrassCurve K) (n : ℤ) (hn : n≠0) (x : K) :
    ∃ z : K, IsRoot (E.Φ n - C x * E.ΨSq n) z := by
  apply IsAlgClosed.exists_root
  apply ne_of_gt
  apply natDegree_pos_iff_degree_pos.mp
  rw [division_equation_degree E n hn x]
  exact pow_pos (Int.natAbs_pos.mpr hn) _
#print axioms division_equation_degree
#print axioms division_equation_has_root
end ATK.BSDEllipticDivisionPolynomialRoot
