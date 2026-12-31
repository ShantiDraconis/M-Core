import ATK.BSDEllipticCofiniteImage20261230
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Finite.Lattice
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticCofiniteImage
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem cofinite_n_divisible_of_nonconstant_rational_coordinate (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (r : RatFunc K) (hnonconst : ∃ k : ℕ, 0<k ∧ (r.num.coeff k ≠ 0 ∨ r.denom.coeff k ≠ 0))
    (B : Set K) (hB : B.Finite)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      z ∉ B → r.denom.eval z ≠ 0 →
      (n • Point.some z w h).xRep = ![r.num.eval z/r.denom.eval z,1]) :
    ∀ P : E.toAffine.Point, ∃ Q : E.toAffine.Point, n • Q=P := by
  classical
  obtain ⟨k,hk,hcoeff⟩ := hnonconst
  let W := {x : K | r.num.coeff k = x * r.denom.coeff k}
  have hW : W.Finite := by
    by_cases hd : r.denom.coeff k = 0
    · have hp : r.num.coeff k ≠ 0 := hcoeff.resolve_right (fun h => h hd)
      apply Set.finite_empty.subset
      intro x hx
      exact (hp (by simpa [W,hd] using hx)).elim
    · apply (Set.finite_singleton (r.num.coeff k / r.denom.coeff k)).subset
      intro x hx
      exact Set.mem_singleton_iff.mpr ((div_eq_iff hd).mpr hx).symm
  let V := (fun z : K => r.num.eval z/r.denom.eval z) '' B ∪ W
  have hV : V.Finite := (hB.image _).union hW
  have hVpre : {P : E.toAffine.Point | P.xRep 0 ∈ V}.Finite := by
    apply Set.Finite.of_finite_fibers (fun P : E.toAffine.Point => P.xRep 0)
    · exact hV.subset (by rintro _ ⟨P,hP,rfl⟩; exact hP)
    · intro x hx
      exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) x).subset (fun P hp => hp.2)
  have hsurj : (Set.range (fun Q : E.toAffine.Point => n • Q))ᶜ.Finite := by
    apply hVpre.subset
    intro P hP
    by_contra hPV
    apply hP
    change ∃ Q : E.toAffine.Point, n • Q=P
    cases P with
    | zero => exact ⟨0,by change n • (0 : E.toAffine.Point)=0; simp⟩
    | some x y h =>
      change x ∉ V at hPV
      let p := r.num - Polynomial.C x * r.denom
      have hpcoeff : p.coeff k ≠ 0 := by
        intro hz
        apply hPV
        right
        exact sub_eq_zero.mp (by simpa [p,Polynomial.coeff_C_mul] using hz)
      have hpdeg : p.degree ≠ 0 := by
        apply ne_of_gt
        apply natDegree_pos_iff_degree_pos.mp
        exact hk.trans_le (le_natDegree_of_ne_zero hpcoeff)
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hpdeg
      have hz0 : r.num.eval z - x*r.denom.eval z=0 := by
        simpa [p,Polynomial.IsRoot.def] using hz
      have hzden : r.denom.eval z≠0 := by
        intro hz'
        have hnum : r.num.eval z=0 := by simpa [hz'] using hz0
        obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
        have hh := congrArg (Polynomial.eval z) hab
        simp [hnum,hz'] at hh
      have hratio : r.num.eval z / r.denom.eval z = x := (div_eq_iff hzden).mpr (sub_eq_zero.mp hz0)
      have hzB : z ∉ B := by
        intro hBz
        exact hPV (Or.inl ⟨z,hBz,hratio⟩)
      obtain ⟨w,hw⟩ := ATK.BSDEllipticTwoDivisible.exists_affine_point E z
      let Q : E.toAffine.Point := Point.some z w hw
      have hrep : (n • Q).xRep = (Point.some x y h).xRep := by
        rw [hcoord z w hw hzB hzden,hratio,Point.xRep_some]
      rcases Point.xRep_eq_xRep_iff.mp hrep with hp|hp
      · exact ⟨Q,hp⟩
      · exact ⟨-Q,by rw [smul_neg,hp,neg_neg]⟩
  letI : Infinite E.toAffine.Point := points_infinite E
  exact surjective_nsmul_of_cofinite n hsurj



#print axioms cofinite_n_divisible_of_nonconstant_rational_coordinate
end ATK.BSDEllipticCofiniteImage
namespace ATK.BSDEllipticUnboundedTwoPrimary
open ATK.BSDEllipticTwoDivisible ATK.BSDEllipticThreeDivisible
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem nonzero_two_torsion (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ T : E.toAffine.Point, (2:ℕ) • T=0 ∧ T≠0 := by
  classical
  have h2 : ((2:ℤ):K) ≠ 0 := by norm_num
  have hp : (E.ΨSq 2).degree ≠ 0 := by
    apply ne_of_gt
    apply natDegree_pos_iff_degree_pos.mp
    rw [E.natDegree_ΨSq h2]
    decide
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (E.ΨSq 2) hp
  have hd : doubleDen E x=0 := by
    simpa only [IsRoot.def,E.ΨSq_two,eval_den] using hx
  obtain ⟨y,hy⟩ := exists_affine_point E x
  have hs : (2*y+E.a₁*x+E.a₃)^2=0 := (doubleDen_eq_square hy.1).trans hd
  have hs0 : 2*y+E.a₁*x+E.a₃=0 := by
    rcases mul_eq_zero.mp (show (2*y+E.a₁*x+E.a₃)*(2*y+E.a₁*x+E.a₃)=0 by simpa [pow_two] using hs) with h|h <;> exact h
  have he : y=E.toAffine.negY x y := by
    rw [WeierstrassCurve.Affine.negY]
    linear_combination hs0
  exact ⟨Point.some x y hy,by rw [two_nsmul,Point.add_self_of_Y_eq he],Point.some_ne_zero hy⟩

theorem exact_two_power_order (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    ∃ Q : E.toAffine.Point, addOrderOf Q=2^(k+1) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T,hT,hT0⟩ := nonzero_two_torsion E
  obtain ⟨Q,hQ⟩ := two_pow_divisible E k T
  refine ⟨Q,addOrderOf_eq_prime_pow ?_ ?_⟩
  · rw [hQ]; exact hT0
  · rw [pow_succ',mul_smul,hQ,hT]

theorem nsmul_infinite_image_of_two_power_order {G : Type*} [AddCommGroup G]
    (h : ∀ k : ℕ, ∃ Q : G, addOrderOf Q=2^(k+1))
    (n : ℕ) (hn : n≠0) :
    (Set.range (fun Q : G => n • Q)).Infinite := by
  classical
  intro hfin
  obtain ⟨M,hM⟩ := (hfin.image addOrderOf).bddAbove
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (n*M) (by decide : 1 < (2:ℕ))
  obtain ⟨Q,hQ⟩ := h k
  have hle : addOrderOf (n • Q) ≤ M := hM ⟨n • Q,⟨Q,rfl⟩,rfl⟩
  have hdiv : addOrderOf Q ∣ n*addOrderOf (n • Q) := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm,mul_smul,addOrderOf_nsmul_eq_zero]
  have hlo : 0 < n*addOrderOf (n • Q) := by
    have hQpos : 0 < addOrderOf Q := by rw [hQ]; positivity
    have hnon : addOrderOf (n • Q) ≠ 0 := by
      rw [addOrderOf_nsmul' Q hn,hQ]
      exact Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_left _ (by positivity)) (Nat.gcd_pos_of_pos_left _ (by positivity)))
    positivity
  have hbound := (Nat.le_of_dvd hlo hdiv).trans (Nat.mul_le_mul_left n hle)
  rw [hQ] at hbound
  have hk' : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
  omega

theorem nsmul_infinite_image (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    (Set.range (fun Q : E.toAffine.Point => n • Q)).Infinite :=
  nsmul_infinite_image_of_two_power_order (exact_two_power_order E) n hn
#print axioms nonzero_two_torsion
#print axioms exact_two_power_order
#print axioms nsmul_infinite_image_of_two_power_order
#print axioms nsmul_infinite_image
end ATK.BSDEllipticUnboundedTwoPrimary

