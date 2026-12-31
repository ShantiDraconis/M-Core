import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace ATK.HodgeKummer38970Arithmetic20261231
noncomputable section

/-- Actual Weierstrass curve, recovered from the exact historical source
Kummer38970A1.lean. No symbolic Picard-rank value feeds these computations. -/
def curve : WeierstrassCurve ℚ := ⟨1,-1,0,-285,1871⟩

theorem discriminant_exact : curve.Δ = 85227390 := by
  norm_num [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

instance curveElliptic : curve.IsElliptic where
  isUnit := by rw [discriminant_exact]; exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem c4_exact : curve.c₄ = 13689 := by
  norm_num [curve,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]

theorem j_exact : curve.j = 130323843/4330 := by
  rw [WeierstrassCurve.j_eq,discriminant_exact,c4_exact]
  norm_num

theorem j_den_exact : curve.j.den = 4330 := by
  rw [j_exact]
  have hh : (((130323843 : ℚ)/4330).den : ℤ) = (4330 : ℤ) := by
    exact Rat.den_div_eq_of_coprime (a := 130323843) (b := 4330) (by decide) (by decide)
  exact Int.ofNat.inj hh

theorem j_not_integer (z : ℤ) : (z : ℚ) ≠ curve.j := by
  intro h
  have hh := congrArg Rat.den h
  rw [Rat.den_intCast,j_den_exact] at hh
  omega

/-- The actual rational j-invariant is not integral over the integers,
not just different from an arbitrarily selected integer. Hence a future
CM-implies-integral theorem for this actual curve will exclude CM. -/
theorem j_not_integral : ¬ IsIntegral ℤ curve.j := by
  intro hi
  have hr : curve.j ∈ Set.range (Rat.cast : ℚ → ℚ) := ⟨curve.j,by simp⟩
  obtain ⟨z,hz⟩ := hi.mem_range_ratCast_iff.mp hr
  exact j_not_integer z hz

/-- The two historical rational points satisfy the real Mathlib curve
equation and nonsingularity condition, checked independently of their metadata. -/
theorem p1_nonsingular : curve.toAffine.Nonsingular 7 10 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff,WeierstrassCurve.Affine.equation_iff]
  norm_num [curve]

theorem p2_nonsingular : curve.toAffine.Nonsingular (55/4) (107/8) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff,WeierstrassCurve.Affine.equation_iff]
  norm_num [curve]

/-- Explicit dependency boundary of the historical no-CM route.
This is not a theorem that CM implies integrality, which is not supplied here. -/
theorem excludes_CM_of_integrality {CM : Prop} (hCM : CM → IsIntegral ℤ curve.j) :
    ¬ CM := fun hc => j_not_integral (hCM hc)

#print axioms discriminant_exact
#print axioms curveElliptic
#print axioms c4_exact
#print axioms j_exact
#print axioms j_den_exact
#print axioms j_not_integer
#print axioms j_not_integral
#print axioms p1_nonsingular
#print axioms p2_nonsingular
#print axioms excludes_CM_of_integrality
end
end ATK.HodgeKummer38970Arithmetic20261231
