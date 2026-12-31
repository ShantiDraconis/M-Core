
import ATK.BSDEllipticThreeDivisible20261230
import Mathlib.FieldTheory.RatFunc.Degree
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticCofiniteImage

theorem surjective_nsmul_of_cofinite {G : Type*} [AddCommGroup G] [Infinite G] (n : ℕ)
    (h : (Set.range (fun Q : G => n • Q))ᶜ.Finite) : ∀ P : G, ∃ Q : G, n • Q=P := by
  classical
  intro P
  let B := (Set.range (fun Q : G => n • Q))ᶜ
  have hf : (B ∪ (fun x : G => P-x) '' B).Finite := h.union (h.image _)
  obtain ⟨u,hu⟩ := hf.infinite_compl.nonempty
  have h1 : u ∈ Set.range (fun Q : G => n • Q) := by
    by_contra hn
    exact hu (Or.inl hn)
  have h2 : P-u ∈ Set.range (fun Q : G => n • Q) := by
    by_contra hn
    apply hu
    right
    exact ⟨P-u,hn,by abel⟩
  obtain ⟨Q,hQ⟩ := h1
  obtain ⟨R,hR⟩ := h2
  change n • Q = u at hQ
  change n • R = P-u at hR
  exact ⟨Q+R,by rw [nsmul_add,hQ,hR]; abel⟩

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem points_infinite (E : WeierstrassCurve K) [E.IsElliptic] :
    Infinite E.toAffine.Point := by
  classical
  let f (x : K) : E.toAffine.Point :=
    Point.some x (Classical.choose (ATK.BSDEllipticTwoDivisible.exists_affine_point E x))
      (Classical.choose_spec (ATK.BSDEllipticTwoDivisible.exists_affine_point E x))
  exact Infinite.of_injective f (by
    intro x y h
    have hh := congrArg (fun P : E.toAffine.Point => P.xRep 0) h
    simpa [f,Point.xRep_some] using hh)

theorem cofinite_n_divisible_of_rational_coordinate (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (r : RatFunc K) (hdeg : 0 < r.intDegree)
    (B : Set K) (hB : B.Finite)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      z ∉ B → r.denom.eval z ≠ 0 →
      (n • Point.some z w h).xRep = ![r.num.eval z/r.denom.eval z,1]) :
    ∀ P : E.toAffine.Point, ∃ Q : E.toAffine.Point, n • Q=P := by
  classical
  have hnd : r.denom ≠ 0 := r.denom_ne_zero
  have hd : r.denom.natDegree < r.num.natDegree := by
    unfold RatFunc.intDegree at hdeg
    omega
  have hn : r.num ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  let V := (fun z : K => r.num.eval z/r.denom.eval z) '' B
  have hV : V.Finite := hB.image _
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
      have hlt : (Polynomial.C x * r.denom).natDegree < r.num.natDegree :=
        lt_of_le_of_lt (natDegree_C_mul_le _ _) hd
      have hpd : p.natDegree = r.num.natDegree := natDegree_sub_eq_left_of_natDegree_lt hlt
      have hpdeg : p.degree ≠ 0 := by
        apply ne_of_gt
        apply natDegree_pos_iff_degree_pos.mp
        omega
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
        exact hPV ⟨z,hBz,hratio⟩
      obtain ⟨w,hw⟩ := ATK.BSDEllipticTwoDivisible.exists_affine_point E z
      let Q : E.toAffine.Point := Point.some z w hw
      have hrep : (n • Q).xRep = (Point.some x y h).xRep := by
        rw [hcoord z w hw hzB hzden,hratio,Point.xRep_some]
      rcases Point.xRep_eq_xRep_iff.mp hrep with hp|hp
      · exact ⟨Q,hp⟩
      · exact ⟨-Q,by rw [smul_neg,hp,neg_neg]⟩
  letI : Infinite E.toAffine.Point := points_infinite E
  exact surjective_nsmul_of_cofinite n hsurj


/-- The full separation law for the division polynomials is not needed for
surjectivity: reduction of the fraction and finite-exception removal suffice. -/
theorem n_divisible_of_generic_division_coordinate
    (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0)
    (B : Set K) (hB : B.Finite)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      z ∉ B → (E.ΨSq (n:ℤ)).eval z≠0 →
      (n • Point.some z w h).xRep =
        ![(E.Φ (n:ℤ)).eval z/(E.ΨSq (n:ℤ)).eval z,1]) :
    ∀ P : E.toAffine.Point, ∃ Q : E.toAffine.Point, n • Q=P := by
  classical
  let p := E.Φ (n:ℤ)
  let q := E.ΨSq (n:ℤ)
  let r : RatFunc K := algebraMap K[X] (RatFunc K) p /
    algebraMap K[X] (RatFunc K) q
  have hncast : ((n:ℤ):K) ≠ 0 := by exact_mod_cast hn
  have hp : p≠0 := E.Φ_ne_zero _
  have hq : q≠0 := E.ΨSq_ne_zero hncast
  have hd : 0 < r.intDegree := by
    unfold r
    rw [RatFunc.intDegree_div ((RatFunc.algebraMap_ne_zero hp)) ((RatFunc.algebraMap_ne_zero hq)),
      RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    change 0 < ((E.Φ (n:ℤ)).natDegree:ℤ) - ((E.ΨSq (n:ℤ)).natDegree:ℤ)
    rw [E.natDegree_Φ,E.natDegree_ΨSq hncast]
    have hpos : 0 < (n:ℤ).natAbs^2 := pow_pos (Int.natAbs_pos.mpr (by exact_mod_cast hn)) _
    omega
  let C := B ∪ {z : K | q.IsRoot z}
  have hC : C.Finite := hB.union (Polynomial.finite_setOfPred_isRoot hq)
  apply cofinite_n_divisible_of_rational_coordinate E n r hd C hC
  intro z w hw hz hrd
  have hzB : z ∉ B := fun h => hz (Or.inl h)
  have hzq : q.eval z ≠ 0 := fun h => hz (Or.inr h)
  have hcross : r.num*q=p*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have he := congrArg (Polynomial.eval z) hcross
  simp only [Polynomial.eval_mul] at he
  have hfrac : r.num.eval z / r.denom.eval z = p.eval z/q.eval z := by
    rw [div_eq_div_iff hrd hzq]
    exact he
  rw [hfrac]
  exact hcoord z w hw hzB hzq
#print axioms n_divisible_of_generic_division_coordinate

#print axioms surjective_nsmul_of_cofinite
#print axioms points_infinite
#print axioms cofinite_n_divisible_of_rational_coordinate
end ATK.BSDEllipticCofiniteImage

