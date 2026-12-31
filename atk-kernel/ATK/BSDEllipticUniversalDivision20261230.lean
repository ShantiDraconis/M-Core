import ATK.BSDEllipticNonconstantTwoPrimary20261230
import ATK.BSDEllipticFiniteTorsion20261230
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.BSDEllipticGenericX
open ATK.BSDEllipticTwoDivisible ATK.BSDEllipticThreeDivisible ATK.BSDEllipticUnboundedTwoPrimary
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Rational coordinates of actual multiplication, outside finitely many
exceptional x values; no division-polynomial identity is assumed. -/
structure GenericX (E : WeierstrassCurve K) (n : ℕ) where
  p : Polynomial K
  q : Polynomial K
  q_ne : q≠0
  bad : Set K
  bad_finite : bad.Finite
  law : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
    z ∉ bad → q.eval z≠0 →
    (n • Point.some z w h).xRep = ![p.eval z/q.eval z,1]

theorem exists_order_gt_x_outside (E : WeierstrassCurve K) [E.IsElliptic]
    (B : Set K) (hB : B.Finite) (N : ℕ) :
    ∃ P : E.toAffine.Point, N < addOrderOf P ∧ P.xRep 0 ∉ B ∧ 0 < addOrderOf P := by
  classical
  have hf : {P : E.toAffine.Point | P.xRep 0 ∈ B}.Finite := by
    apply Set.Finite.of_finite_fibers (fun P : E.toAffine.Point => P.xRep 0)
    · exact hB.subset (by rintro _ ⟨P,hP,rfl⟩; exact hP)
    · intro x hx
      exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) x).subset (fun P hp => hp.2)
  obtain ⟨M,hM⟩ := (hf.image addOrderOf).bddAbove
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max M N) (by decide : 1 < (2:ℕ))
  obtain ⟨P,hP⟩ := exact_two_power_order E k
  have hk' : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
  have hlarge : max M N < addOrderOf P := by rw [hP]; omega
  refine ⟨P,lt_of_le_of_lt (le_max_right _ _) hlarge,?_,by rw [hP]; positivity⟩
  intro hp
  have hh : addOrderOf P ≤ M := hM ⟨P,hp,rfl⟩
  omega

theorem numerator_ne_X_mul (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : 2≤n) (g : GenericX E n) : g.p ≠ X*g.q := by
  classical
  intro he
  let B := g.bad ∪ {z : K | g.q.IsRoot z}
  have hB : B.Finite := g.bad_finite.union (Polynomial.finite_setOfPred_isRoot g.q_ne)
  obtain ⟨P,hP,hPB,hP0⟩ := exists_order_gt_x_outside E B hB (n+1)
  cases P with
  | zero =>
    change n+1 < addOrderOf (0 : E.toAffine.Point) at hP
    simp at hP
  | some x y h =>
    change x ∉ B at hPB
    have hb : x∉g.bad := fun h => hPB (Or.inl h)
    have hq : g.q.eval x≠0 := fun h => hPB (Or.inr h)
    have hl := g.law x y h hb hq
    have hrs : g.p.eval x/g.q.eval x=x := by
      apply (div_eq_iff hq).mpr
      rw [he,Polynomial.eval_mul,Polynomial.eval_X]
    rw [hrs,←Point.xRep_some h] at hl
    rcases Point.xRep_eq_xRep_iff.mp hl with hm|hm
    · have hz : (n-1) • Point.some x y h = 0 := by
        apply add_right_cancel (b:=Point.some x y h)
        rw [zero_add]
        calc
          (n-1) • Point.some x y h + Point.some x y h = ((n-1)+1) • Point.some x y h := by rw [add_nsmul,one_nsmul]
          _ = n • Point.some x y h := by rw [Nat.sub_add_cancel (by omega : 1≤n)]
          _ = Point.some x y h := hm
      have hd := Nat.le_of_dvd (by omega : 0<n-1) (addOrderOf_dvd_of_nsmul_eq_zero hz)
      omega
    · have hz : (n+1) • Point.some x y h = 0 := by rw [add_nsmul,hm,one_nsmul,neg_add_cancel]
      have hd := Nat.le_of_dvd (by omega : 0<n+1) (addOrderOf_dvd_of_nsmul_eq_zero hz)
      omega

noncomputable def generic_one (E : WeierstrassCurve K) : GenericX E 1 where
  p := X
  q := 1
  q_ne := one_ne_zero
  bad := ∅
  bad_finite := Set.finite_empty
  law := by intro z w h _ _; simp [Point.xRep_some]

noncomputable def generic_two (E : WeierstrassCurve K) : GenericX E 2 where
  p := E.Φ 2
  q := E.ΨSq 2
  q_ne := E.ΨSq_ne_zero (by norm_num : ((2:ℤ):K) ≠0)
  bad := ∅
  bad_finite := Set.finite_empty
  law := by
    intro z w h _ hd
    exact ATK.BSDEllipticFiniteTorsion.double_coordinate E z w h hd

noncomputable def generic_step (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : 1≤n) (a : GenericX E n) (b : GenericX E (n+1)) : GenericX E (n+2) := by
  classical
  let D := (X*b.q-b.p)^2
  let S := 2*X*b.p*(X*b.q+b.p)+C E.b₂*X*b.p*b.q+
        C E.b₄*(X*b.q+b.p)*b.q+C E.b₆*b.q^2
  have hD : D≠0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (numerator_ne_X_mul E (n+1) (by omega) b)))
  let Q := D*a.q
  have hQ : Q≠0 := mul_ne_zero hD a.q_ne
  let B := a.bad ∪ b.bad ∪ {z : K | b.q.IsRoot z}
  refine ⟨S*a.q-D*a.p, Q, hQ, B,
    (a.bad_finite.union b.bad_finite).union (Polynomial.finite_setOfPred_isRoot b.q_ne), ?_⟩
  intro z w hw hz hq
  change (D*a.q).eval z ≠0 at hq
  rw [Polynomial.eval_mul] at hq
  have hdz : D.eval z≠0 := left_ne_zero_of_mul hq
  have haq : a.q.eval z≠0 := right_ne_zero_of_mul hq
  have hbq : b.q.eval z≠0 := fun h => hz (Or.inr h)
  have hab : z∉a.bad := fun h => hz (Or.inl (Or.inl h))
  have hbb : z∉b.bad := fun h => hz (Or.inl (Or.inr h))
  let P : E.toAffine.Point := Point.some z w hw
  have ha := a.law z w hw hab haq
  have hb := b.law z w hw hbb hbq
  change (n • P).xRep = _ at ha
  change ((n+1) • P).xRep = _ at hb
  generalize hU : (n+1) • P = U at hb
  cases U with
  | zero =>
    have hbad := congrArg (fun v : Fin 2 → K => v 1) hb
    simp [Point.xRep_zero, show (Point.zero : E.toAffine.Point)=0 from rfl] at hbad
  | some u v hu =>
    have hrv : u=b.p.eval z/b.q.eval z := by
      have hm := congrArg (fun v : Fin 2 → K => v 0) hb
      simpa [Point.xRep_some] using hm
    have hdiff : z ≠ u := by
      intro he
      apply hdz
      have hr : z*b.q.eval z=b.p.eval z := by
        exact ((div_eq_iff hbq).mp (he.trans hrv).symm).symm
      simp [D,hr]
    have hsum := sum_x_coords hw hu hdiff
    change ((P+Point.some u v hu).xRep 0)+((P-Point.some u v hu).xRep 0)=_ at hsum
    have hplus : P+Point.some u v hu=(n+2) • P := by
      rw [←hU]
      calc P+(n+1) • P = (n+1) • P+P := add_comm _ _
           _ = (n+2) • P := by simp only [show n+2=(n+1)+1 by omega,add_nsmul,one_nsmul]
    have hminus : P-Point.some u v hu= -(n • P) := by rw [←hU,add_nsmul,one_nsmul]; abel
    rw [hplus,hminus,Point.xRep_neg,ha] at hsum
    simp only [Matrix.cons_val_zero] at hsum
    have hDval : D.eval z=(z*b.q.eval z-b.p.eval z)^2 := by simp [D]
    have hSval : S.eval z=2*z*b.p.eval z*(z*b.q.eval z+b.p.eval z)+E.b₂*z*b.p.eval z*b.q.eval z+
        E.b₄*(z*b.q.eval z+b.p.eval z)*b.q.eval z+E.b₆*(b.q.eval z)^2 := by simp [S]
    have hcalc : (2*z*u*(z+u)+E.b₂*z*u+E.b₄*(z+u)+E.b₆)/(z-u)^2=S.eval z/D.eval z := by
      rw [hrv,hSval,hDval]
      have hne : z*b.q.eval z-b.p.eval z≠0 := by
        intro hz0; exact hdz (by rw [hDval,hz0]; norm_num)
      field_simp
      <;> ring
    rw [hcalc] at hsum
    have hfirst : ((n+2) • P).xRep 0 = (S.eval z*a.q.eval z-D.eval z*a.p.eval z)/(D.eval z*a.q.eval z) := by
      calc
        ((n+2) • P).xRep 0 = S.eval z/D.eval z-a.p.eval z/a.q.eval z := eq_sub_of_add_eq hsum
        _ = _ := by field_simp <;> ring
    have hsecond : ((n+2) • P).xRep 1=1 := by
      have hh := Point.xRep_add_of_X_ne hw hu hdiff
      change (P+Point.some u v hu).xRep=_ at hh
      rw [hplus] at hh
      simpa using congrArg (fun v : Fin 2 → K => v 1) hh
    funext i
    fin_cases i
    · simpa [Q] using hfirst
    · simpa using hsecond

noncomputable def generic_all (E : WeierstrassCurve K) [E.IsElliptic] :
    (n : ℕ) → GenericX E (n+1)
  | 0 => generic_one E
  | 1 => generic_two E
  | n+2 => generic_step E (n+1) (by omega) (generic_all E n) (generic_all E (n+1))
#print axioms exists_order_gt_x_outside
#print axioms numerator_ne_X_mul
#print axioms generic_step
#print axioms generic_all
end ATK.BSDEllipticGenericX

namespace ATK.BSDEllipticGenericX
open ATK.BSDEllipticCofiniteImage ATK.BSDEllipticUnboundedTwoPrimary
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem generic_coordinate_surjective (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) (g : GenericX E n) :
    ∀ P : E.toAffine.Point, ∃ Q : E.toAffine.Point, n • Q=P := by
  classical
  let r : RatFunc K := algebraMap K[X] (RatFunc K) g.p /
    algebraMap K[X] (RatFunc K) g.q
  let B := g.bad ∪ {z : K | g.q.IsRoot z}
  have hB : B.Finite := g.bad_finite.union (Polynomial.finite_setOfPred_isRoot g.q_ne)
  have hcoord (z w : K) (h : E.toAffine.Nonsingular z w) (hz : z∉B)
      (hd : r.denom.eval z≠0) :
      (n • Point.some z w h).xRep=![r.num.eval z/r.denom.eval z,1] := by
    have hb : z∉g.bad := fun hh => hz (Or.inl hh)
    have hq : g.q.eval z≠0 := fun hh => hz (Or.inr hh)
    have hcross : r.num*g.q=g.p*r.denom := (RatFunc.num_mul_eq_mul_denom_iff g.q_ne).mpr rfl
    have he := congrArg (Polynomial.eval z) hcross
    simp only [Polynomial.eval_mul] at he
    have hratio : r.num.eval z/r.denom.eval z=g.p.eval z/g.q.eval z :=
      (div_eq_div_iff hd hq).mpr he
    rw [hratio]
    exact g.law z w h hb hq
  have hnonconst : ∃ k : ℕ, 0<k ∧ (r.num.coeff k ≠ 0 ∨ r.denom.coeff k ≠ 0) := by
    by_contra hh
    push_neg at hh
    have hp : r.num=Polynomial.C (r.num.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simpa only [Polynomial.coeff_C,if_neg (by omega : k+1≠0)] using (hh (k+1) (by omega)).1
    have hq : r.denom=Polynomial.C (r.denom.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simpa only [Polynomial.coeff_C,if_neg (by omega : k+1≠0)] using (hh (k+1) (by omega)).2
    have hd : r.denom.coeff 0≠0 := by
      intro hd
      exact r.denom_ne_zero (hq.trans (by simp [hd]))
    let A := {P : E.toAffine.Point | P.xRep 0 ∈ B}
    have hA : A.Finite := by
      apply Set.Finite.of_finite_fibers (fun P : E.toAffine.Point => P.xRep 0)
      · exact hB.subset (by rintro _ ⟨P,hP,rfl⟩; exact hP)
      · intro x hx
        exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) x).subset (fun P hp => hp.2)
    let V := {P : E.toAffine.Point | P.xRep 0 = r.num.coeff 0/r.denom.coeff 0}
    have hV : V.Finite := WeierstrassCurve.Affine.finite_preimage_xRep0 _
    have hf : ((fun Q : E.toAffine.Point => n • Q) '' A ∪ V ∪ {0}).Finite :=
      ((hA.image _).union hV).union (Set.finite_singleton 0)
    apply nsmul_infinite_image E n hn
    apply hf.subset
    rintro _ ⟨P,rfl⟩
    by_cases hP : P ∈ A
    · exact Or.inl (Or.inl ⟨P,hP,rfl⟩)
    · cases P with
      | zero =>
        right
        change n • (0 : E.toAffine.Point) ∈ {0}
        simp
      | some z w hw =>
        left
        right
        change z∉B at hP
        have hden_eval : r.denom.eval z=r.denom.coeff 0 := (congrArg (Polynomial.eval z) hq).trans (Polynomial.eval_C)
        have hnum_eval : r.num.eval z=r.num.coeff 0 := (congrArg (Polynomial.eval z) hp).trans (Polynomial.eval_C)
        have he := hcoord z w hw hP (by rwa [hden_eval])
        have hev := congrArg (fun v : Fin 2 → K => v 0) he
        change (n • Point.some z w hw).xRep 0 = _
        simpa only [Matrix.cons_val_zero,hnum_eval,hden_eval] using hev
  exact cofinite_n_divisible_of_nonconstant_rational_coordinate E n r hnonconst B hB hcoord

theorem all_n_divisible (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) (P : E.toAffine.Point) :
    ∃ Q : E.toAffine.Point, n•Q=P := by
  cases n with
  | zero => contradiction
  | succ k => exact generic_coordinate_surjective E (k+1) (by omega) (generic_all E k) P


theorem generic_torsion_finite (E : WeierstrassCurve K) (n : ℕ) (g : GenericX E n) :
    Finite {P : E.toAffine.Point // n • P=0} := by
  classical
  let B := g.bad ∪ {z : K | g.q.IsRoot z}
  have hB : B.Finite := g.bad_finite.union (Polynomial.finite_setOfPred_isRoot g.q_ne)
  have hf : {P : E.toAffine.Point | P.xRep 0 ∈ B}.Finite := by
    apply Set.Finite.of_finite_fibers (fun P : E.toAffine.Point => P.xRep 0)
    · exact hB.subset (by rintro _ ⟨P,hP,rfl⟩; exact hP)
    · intro x hx
      exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) x).subset (fun P hp => hp.2)
  have hs : {P : E.toAffine.Point | n • P=0}.Finite := by
    apply (hf.union (Set.finite_singleton 0)).subset
    intro P hP
    by_contra hnot
    have hPB : P.xRep 0 ∉ B := fun h => hnot (Or.inl h)
    cases P with
    | zero => exact hnot (Or.inr rfl)
    | some x y h =>
      change x∉B at hPB
      have hb : x∉g.bad := fun h => hPB (Or.inl h)
      have hd : g.q.eval x≠0 := fun h => hPB (Or.inr h)
      have he := g.law x y h hb hd
      change n • Point.some x y h=0 at hP
      rw [hP,Point.xRep_zero] at he
      have hh := congrArg (fun v : Fin 2 → K => v 1) he
      simp at hh
  exact hs

theorem all_n_torsion_finite (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) : Finite {P : E.toAffine.Point // n•P=0} := by
  cases n with
  | zero => contradiction
  | succ k => exact generic_torsion_finite E (k+1) (generic_all E k)

#print axioms generic_torsion_finite
#print axioms all_n_torsion_finite

#print axioms generic_coordinate_surjective
#print axioms all_n_divisible
end ATK.BSDEllipticGenericX

