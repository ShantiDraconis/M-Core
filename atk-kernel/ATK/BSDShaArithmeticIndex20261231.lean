import ATK.BSDShaPeriodSquareBounds20261231
import ATK.BSDShaAffineOrbitIndex20261231

/-! The actual arithmetic index is the greatest common divisor of finite
splitting degrees; it is not identified with the minimal splitting degree.
The native affine orbit partition proves the classical square-divisibility
bound on the index without assuming global Sha finiteness or reciprocity. -/
namespace ATK.BSDShaArithmeticIndex
open Classical WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaMinimumSplittingDegree
open ATK.BSDShaPeriodSquareBounds ATK.BSDShaAffineOrbitIndex

def CommonSplittingDivisor (E : WeierstrassCurve ℚ) (a : sha E) (m : ℕ) : Prop :=
  ∀ d, DegreeRealized E a d → m ∣ d

/-- Compute the gcd via the finite interval of divisors of the attained
minimal degree; no infinite search is assumed to terminate. -/
noncomputable def arithmeticIndex (E : WeierstrassCurve ℚ) (a : sha E) : ℕ :=
  Nat.findGreatest (CommonSplittingDivisor E a) (minDegree E a)

theorem index_is_common (E : WeierstrassCurve ℚ) (a : sha E) :
    CommonSplittingDivisor E a (arithmeticIndex E a) := by
  unfold arithmeticIndex
  exact Nat.findGreatest_spec (Nat.succ_le_of_lt (minDegree_pos E a)) (fun d _ => one_dvd d)

theorem index_pos (E : WeierstrassCurve ℚ) (a : sha E) : 0<arithmeticIndex E a := by
  unfold arithmeticIndex
  exact Nat.le_findGreatest (Nat.succ_le_of_lt (minDegree_pos E a)) (fun d _ => one_dvd d)

theorem index_dvd_minDegree (E : WeierstrassCurve ℚ) (a : sha E) :
    arithmeticIndex E a ∣ minDegree E a :=
  index_is_common E a _ (minDegree_realized E a)

/-- Any common divisor divides the index. The numerical maximizer is a true
gcd in the divisibility order, certified via the lcm of two common divisors. -/
theorem common_dvd_index (E : WeierstrassCurve ℚ) (a : sha E) (m : ℕ)
    (hm : CommonSplittingDivisor E a m) : m ∣ arithmeticIndex E a := by
  have hi := index_is_common E a
  have hL : CommonSplittingDivisor E a (Nat.lcm m (arithmeticIndex E a)) :=
    fun d hd => Nat.lcm_dvd (hm d hd) (hi d hd)
  have hmb : Nat.lcm m (arithmeticIndex E a) ≤ minDegree E a :=
    Nat.le_of_dvd (minDegree_pos E a) (hL _ (minDegree_realized E a))
  have hle : Nat.lcm m (arithmeticIndex E a) ≤ arithmeticIndex E a := by
    unfold arithmeticIndex
    exact Nat.le_findGreatest hmb hL
  have hm0 : 0<m := by
    apply Nat.pos_of_ne_zero
    intro h0
    have h := hm _ (minDegree_realized E a)
    rw [h0,Nat.zero_dvd] at h
    exact (minDegree_pos E a).ne' h
  have hge : arithmeticIndex E a ≤ Nat.lcm m (arithmeticIndex E a) :=
    Nat.le_of_dvd (Nat.lcm_pos hm0 (index_pos E a)) (Nat.dvd_lcm_right _ _)
  have he := le_antisymm hle hge
  have hd := Nat.dvd_lcm_left m (arithmeticIndex E a)
  rwa [he] at hd

theorem common_iff_dvd_index (E : WeierstrassCurve ℚ) (a : sha E) (m : ℕ) :
    CommonSplittingDivisor E a m ↔ m ∣ arithmeticIndex E a := by
  constructor
  · exact common_dvd_index E a m
  · intro h d hd
    exact h.trans (index_is_common E a d hd)

theorem period_dvd_index (E : WeierstrassCurve ℚ) (a : sha E) :
    addOrderOf a ∣ arithmeticIndex E a :=
  common_dvd_index E a _ (fun d hd => period_dvd_realized_degree E a hd)

/-- The square bound on the actual arithmetic index follows from the sum of
actual affine splitting-orbit degrees and the historical n² theorem. -/
theorem index_dvd_square_of_killed (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (ha : n • a = 0) : arithmeticIndex E a ∣ n^2 := by
  have h := common_splitting_divisor_dvd_geometric_torsion_card E a n (arithmeticIndex E a) hn ha
    (index_is_common E a)
  rwa [actual_geometric_torsion_card_square E n hn] at h

theorem actual_period_index_square_divisibility (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) : addOrderOf a ∣ arithmeticIndex E a ∧
      arithmeticIndex E a ∣ minDegree E a ∧ arithmeticIndex E a ∣ addOrderOf a ^ 2 :=
  ⟨period_dvd_index E a,index_dvd_minDegree E a,
    index_dvd_square_of_killed E a _ (actual_period_pos E a) (addOrderOf_nsmul_eq_zero a)⟩

/-- The arithmetic index divided by the exact period is a divisor of that
period, stronger than merely an upper bound and not an equality claim. -/
theorem index_exact_period_multiplier (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) : ∃ j : ℕ, j ∣ addOrderOf a ∧ arithmeticIndex E a = addOrderOf a*j := by
  obtain ⟨hd,_,hu⟩ := actual_period_index_square_divisibility E a
  obtain ⟨j,hj⟩ := hd
  refine ⟨j,?_,hj⟩
  rw [hj,pow_two] at hu
  exact Nat.dvd_of_mul_dvd_mul_left (actual_period_pos E a) hu

/-- Prime-period index dichotomy without assuming period-index equality. -/
theorem prime_period_index_dichotomy (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (p : ℕ) (hp : p.Prime) (ha : addOrderOf a = p) :
    arithmeticIndex E a = p ∨ arithmeticIndex E a = p^2 := by
  obtain ⟨j,hj,he⟩ := index_exact_period_multiplier E a
  rw [ha] at hj he
  rcases (Nat.dvd_prime hp).mp hj with h | h
  · left
    simpa [h] using he
  · right
    simpa [h,pow_two] using he

set_option pp.fullNames true
#print axioms arithmeticIndex
#print axioms index_is_common
#print axioms index_pos
#print axioms index_dvd_minDegree
#print axioms common_dvd_index
#print axioms common_iff_dvd_index
#print axioms period_dvd_index
#print axioms index_dvd_square_of_killed
#print axioms actual_period_index_square_divisibility
#print axioms index_exact_period_multiplier
#print axioms prime_period_index_dichotomy
end ATK.BSDShaArithmeticIndex
