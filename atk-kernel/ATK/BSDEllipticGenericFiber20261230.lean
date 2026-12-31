import ATK.BSDEllipticUniversalDivision20261230
import Mathlib.FieldTheory.RatFunc.Degree
import ATK.BSDEllipticDominantCoordinate20261230
import ATK.BSDEllipticTwoTorsionCardinality20261230
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.BSDEllipticGenericFiber
open ATK.BSDEllipticGenericX ATK.BSDEllipticTwoDivisible
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- A finite-exception generic coordinate description gives an actual bijection
between a non-two-torsion division fibre and the roots of its reduced numerator
minus the target x-coordinate times the reduced denominator. No separability
or degree formula is assumed. -/
noncomputable def fiberEquivRoots
    (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ) (r : RatFunc K)
    (B : Set K)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      z ∉ B → r.denom.eval z ≠ 0 →
      (n • Point.some z w h).xRep = ![r.num.eval z/r.denom.eval z,1])
    (x y : K) (h : E.toAffine.Nonsingular x y)
    (hneg : (Point.some x y h : E.toAffine.Point) ≠ -Point.some x y h)
    (hgood : ∀ Q : E.toAffine.Point, n • Q=Point.some x y h →
      Q.xRep 0 ∉ B ∧ r.denom.eval (Q.xRep 0) ≠ 0)
    (hrootgood : ∀ z : K, (r.num - C x * r.denom).IsRoot z → z ∉ B) :
    {Q : E.toAffine.Point // n • Q=Point.some x y h} ≃
    {z : K // (r.num-C x*r.denom).IsRoot z} := by
  classical
  let f : {Q : E.toAffine.Point // n • Q=Point.some x y h} →
      {z : K // (r.num-C x*r.denom).IsRoot z} := fun Q => ⟨Q.val.xRep 0, by
    have hq := hgood Q.val Q.property
    generalize hQ : Q.val = P at *
    cases P with
    | zero =>
      have he := Q.property
      rw [hQ] at he
      change n • (0 : E.toAffine.Point) = Point.some x y h at he
      rw [nsmul_zero] at he
      change (Point.zero : E.toAffine.Point)=Point.some x y h at he
      cases he
    | some z w hw =>
      have he := Q.property
      rw [hQ] at he
      have hs := hcoord z w hw (by simpa [Point.xRep_some] using hq.1)
        (by simpa [Point.xRep_some] using hq.2)
      rw [he,Point.xRep_some] at hs
      have hv := congrArg (fun v : Fin 2 → K => v 0) hs
      simp only [Matrix.cons_val_zero] at hv
      have hd : r.denom.eval z ≠ 0 := by simpa [Point.xRep_some] using hq.2
      have heval := (div_eq_iff hd).mp hv.symm
      simpa [Point.xRep_some,Polynomial.IsRoot.def,sub_eq_zero] using heval⟩
  apply Equiv.ofBijective f
  constructor
  · intro P Q hPQ
    apply Subtype.ext
    have hx := congrArg Subtype.val hPQ
    change P.val.xRep 0 = Q.val.xRep 0 at hx
    have hneP : P.val ≠ 0 := by
      intro he
      have hp := P.property
      rw [he,nsmul_zero] at hp
      change (Point.zero : E.toAffine.Point)=Point.some x y h at hp
      cases hp
    have hneQ : Q.val ≠ 0 := by
      intro he
      have hp := Q.property
      rw [he,nsmul_zero] at hp
      change (Point.zero : E.toAffine.Point)=Point.some x y h at hp
      cases hp
    have hrep : P.val.xRep = Q.val.xRep := by
      funext i
      fin_cases i
      · exact hx
      · have ha : P.val.xRep 1 = 1 := by
          cases hp : P.val with
          | zero => exact False.elim (hneP hp)
          | some z w hw => simp [Point.xRep_some]
        have hb : Q.val.xRep 1 = 1 := by
          cases hq : Q.val with
          | zero => exact False.elim (hneQ hq)
          | some z w hw => simp [Point.xRep_some]
        exact ha.trans hb.symm
    rcases Point.xRep_eq_xRep_iff.mp hrep with he|he
    · exact he
    · exfalso
      apply hneg
      calc
        Point.some x y h = n • P.val := P.property.symm
        _ = -(n • Q.val) := by rw [he,smul_neg]
        _ = -Point.some x y h := by rw [Q.property]
  · intro z
    have hz0 : r.num.eval z.val-x*r.denom.eval z.val=0 := by
      simpa [Polynomial.IsRoot.def] using z.property
    have hd : r.denom.eval z.val≠0 := by
      intro hz
      have hn : r.num.eval z.val=0 := by simpa [hz] using hz0
      obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
      have he := congrArg (Polynomial.eval z.val) hab
      simp [hn,hz] at he
    have hr : r.num.eval z.val/r.denom.eval z.val=x :=
      (div_eq_iff hd).mpr (sub_eq_zero.mp hz0)
    obtain ⟨w,hw⟩ := exists_affine_point E z.val
    let Q : E.toAffine.Point := Point.some z.val w hw
    have he : (n • Q).xRep = (Point.some x y h).xRep := by
      rw [hcoord z.val w hw (hrootgood z.val z.property) hd,hr,Point.xRep_some]
    rcases Point.xRep_eq_xRep_iff.mp he with hQ|hQ
    · exact ⟨⟨Q,hQ⟩,Subtype.ext (by simp [f,Q,Point.xRep_some])⟩
    · exact ⟨⟨-Q,by rw [smul_neg,hQ,neg_neg]⟩,
        Subtype.ext (by simp [f,Q,Point.xRep_neg,Point.xRep_some])⟩

/-- The Wronskian of the reduced rational coordinate is nonzero in characteristic
zero. This is proved from coprimality and derivative degree, rather than imposed. -/
theorem wronskian_ne_zero (r : RatFunc K) (h : 0 < r.num.natDegree) :
    r.num.derivative*r.denom-r.num*r.denom.derivative ≠ 0 := by
  intro he
  have hdd : r.num.derivative≠0 := derivative_ne_zero.mpr h.ne'
  have hdvd : r.num ∣ r.num.derivative*r.denom :=
    ⟨r.denom.derivative,(sub_eq_zero.mp he)⟩
  have hh := r.isCoprime_num_denom.dvd_of_dvd_mul_right hdvd
  exact (not_le_of_gt (natDegree_derivative_lt h.ne')) (natDegree_le_of_dvd hh hdd)

/-- Away from finitely many critical values the polynomial fibre has distinct roots. -/
theorem generic_fiber_separable (r : RatFunc K) (x : K)
    (hd : r.denom.natDegree < r.num.natDegree)
    (hx : x ∉ (fun z : K => r.num.eval z/r.denom.eval z) ''
      {z : K | (r.num.derivative*r.denom-r.num*r.denom.derivative).IsRoot z}) :
    (r.num-C x*r.denom).Separable := by
  classical
  let p := r.num-C x*r.denom
  have hpd : p.natDegree=r.num.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hd)
  have hp : p≠0 := ne_zero_of_natDegree_gt (by omega : 0<p.natDegree)
  apply (nodup_roots_iff_of_splits hp (IsAlgClosed.splits p)).mp
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [p.count_roots]
  by_contra hn
  have hz := (one_lt_rootMultiplicity_iff_isRoot hp).mp (by omega : 1<p.rootMultiplicity z)
  have h0 : r.num.eval z - x*r.denom.eval z=0 := by
    simpa [p,IsRoot.def] using hz.1
  have h1 : r.num.derivative.eval z - x*r.denom.derivative.eval z=0 := by
    simpa [p,IsRoot.def,derivative_sub,derivative_mul] using hz.2
  have hzden : r.denom.eval z≠0 := by
    intro h
    have hnum : r.num.eval z=0 := by simpa [h] using h0
    obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
    have hh := congrArg (Polynomial.eval z) hab
    simp [hnum,h] at hh
  apply hx
  refine ⟨z,?_,(div_eq_iff hzden).mpr (sub_eq_zero.mp h0)⟩
  change (r.num.derivative*r.denom-r.num*r.denom.derivative).eval z=0
  simp only [eval_sub,eval_mul]
  rw [sub_eq_zero.mp h0,sub_eq_zero.mp h1]
  ring

/-- Exact cardinality of the geometric n-torsion is the reduced numerator's
degree. The denominator is smaller, by the independently proved polar order.
This counts actual points, not roots with multiplicities or with either sign. -/
theorem card_eq_reduced_degree (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ)
    (hn : n≠0) (r : RatFunc K) (hd : r.denom.natDegree<r.num.natDegree)
    (B : Set K) (hB : B.Finite)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      z ∉ B → r.denom.eval z ≠ 0 →
      (n • Point.some z w h).xRep = ![r.num.eval z/r.denom.eval z,1]) :
    Nat.card {Q : E.toAffine.Point // n • Q=0}=r.num.natDegree := by
  classical
  let Cbad := B ∪ {z : K | r.denom.IsRoot z}
  have hC : Cbad.Finite := hB.union (Polynomial.finite_setOfPred_isRoot r.denom_ne_zero)
  let U := {Q : E.toAffine.Point | Q.xRep 0 ∈ Cbad}
  have hU : U.Finite := by
    apply Set.Finite.of_finite_fibers (fun Q : E.toAffine.Point => Q.xRep 0)
    · exact hC.subset (by rintro _ ⟨Q,hQ,rfl⟩; exact hQ)
    · intro z hz
      exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) z).subset (fun Q hQ => hQ.2)
  let W := r.num.derivative*r.denom-r.num*r.denom.derivative
  have hW : W≠0 := wronskian_ne_zero r (by omega)
  let V := (fun Q : E.toAffine.Point => (n • Q).xRep 0) '' U ∪
    (fun z : K => r.num.eval z/r.denom.eval z) '' (B ∪ {z : K | W.IsRoot z})
  have hV : V.Finite := (hU.image _).union ((hB.union
    (Polynomial.finite_setOfPred_isRoot hW)).image _)
  obtain ⟨P,hP,hPV,_⟩ := exists_order_gt_x_outside E V hV 2
  cases P with
  | zero => change 2<addOrderOf (0:E.toAffine.Point) at hP; simp at hP
  | some x y h =>
    change x ∉ V at hPV
    have hneg : (Point.some x y h : E.toAffine.Point) ≠ -Point.some x y h := by
      intro he
      have hz : 2 • (Point.some x y h : E.toAffine.Point)=0 := by
        rw [two_nsmul]
        calc
          Point.some x y h + Point.some x y h = -Point.some x y h + Point.some x y h := congrArg (fun P : E.toAffine.Point => P + Point.some x y h) he
          _ = 0 := neg_add_cancel _
      have hle := Nat.le_of_dvd (by decide : 0<2) (addOrderOf_dvd_of_nsmul_eq_zero hz)
      omega
    have hgood : ∀ Q : E.toAffine.Point, n • Q=Point.some x y h →
        Q.xRep 0∉B ∧ r.denom.eval (Q.xRep 0)≠0 := by
      intro Q hQ
      have hu : Q ∉ U := by
        intro hh
        apply hPV
        left
        exact ⟨Q,hh,by change (n • Q).xRep 0=x; rw [hQ]; simp [Point.xRep_some]⟩
      exact ⟨fun h => hu (Or.inl h),fun h => hu (Or.inr h)⟩
    let p := r.num-C x*r.denom
    have hpd : p.natDegree = r.num.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hd)
    have hp : p≠0 := ne_zero_of_natDegree_gt (by omega : 0<p.natDegree)
    have hrootgood : ∀ z : K, p.IsRoot z → z∉B := by
      intro z hz hb
      have hz0 : r.num.eval z-x*r.denom.eval z=0 := by simpa [p,IsRoot.def] using hz
      have hzden : r.denom.eval z≠0 := by
        intro h0
        have hnum : r.num.eval z=0 := by simpa [h0] using hz0
        obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
        have hh := congrArg (Polynomial.eval z) hab
        simp [hnum,h0] at hh
      apply hPV
      right
      exact ⟨z,Or.inl hb,(div_eq_iff hzden).mpr (sub_eq_zero.mp hz0)⟩
    have hsep : p.Separable := generic_fiber_separable r x hd (fun hx => by
      apply hPV
      right
      obtain ⟨z,hz,rfl⟩ := hx
      exact ⟨z,Or.inr hz,rfl⟩)
    obtain ⟨Q,hQ⟩ := all_n_divisible E n hn (Point.some x y h)
    let e := ATK.BSDEllipticTwoTorsionCardinality.fiberEquivLayer E.toAffine.Point n
      (Point.some x y h) Q hQ
    let e' := fiberEquivRoots E n r B hcoord x y h hneg hgood hrootgood
    let e'' : {z : K // p.IsRoot z} ≃ p.rootSet K := Equiv.subtypeEquivRight (fun z => by
      rw [Polynomial.mem_rootSet_of_ne hp]
      simp [IsRoot.def])
    calc
      Nat.card {Q : E.toAffine.Point // n • Q=0} =
          Nat.card {Q : E.toAffine.Point // n • Q=Point.some x y h} := Nat.card_congr e.symm
      _ = Nat.card {z : K // p.IsRoot z} := Nat.card_congr e'
      _ = Nat.card (p.rootSet K) := Nat.card_congr e''
      _ = p.natDegree := by
        rw [Nat.card_eq_fintype_card]
        exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _)
      _ = r.num.natDegree := hpd

/-- For the concrete recursively constructed coordinate, without any new
geometric or separation hypothesis: exact finite cardinal = reduced degree.
The remaining n² question is now purely the degree of this reduced fraction. -/
theorem actual_card_eq_reduced_degree (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    let g := generic_all E k
    let r : RatFunc K := algebraMap K[X] (RatFunc K) g.p /
      algebraMap K[X] (RatFunc K) g.q
    Nat.card {Q : E.toAffine.Point // (k+1) • Q=0}=r.num.natDegree := by
  dsimp only
  let g := generic_all E k
  let r : RatFunc K := algebraMap K[X] (RatFunc K) g.p /
      algebraMap K[X] (RatFunc K) g.q
  change Nat.card {Q : E.toAffine.Point // (k+1) • Q=0}=r.num.natDegree
  have hd := ATK.BSDEllipticDominantCoordinate.generic_all_intDegree E k
  change r.intDegree=1 at hd
  unfold RatFunc.intDegree at hd
  have hdeg : r.denom.natDegree<r.num.natDegree := by omega
  let B := g.bad ∪ {z : K | g.q.IsRoot z}
  have hB : B.Finite := g.bad_finite.union (Polynomial.finite_setOfPred_isRoot g.q_ne)
  apply card_eq_reduced_degree E (k+1) (by omega) r hdeg B hB
  intro z w h hz hden
  have hb : z∉g.bad := fun hh => hz (Or.inl hh)
  have hq : g.q.eval z≠0 := fun hh => hz (Or.inr hh)
  have hc : r.num*g.q=g.p*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff g.q_ne).mpr rfl
  have he := congrArg (Polynomial.eval z) hc
  simp only [Polynomial.eval_mul] at he
  rw [(div_eq_div_iff hden hq).mpr he]
  exact g.law z w h hb hq

set_option pp.fullNames true
#print axioms fiberEquivRoots
#print axioms wronskian_ne_zero
#print axioms generic_fiber_separable
#print axioms card_eq_reduced_degree
#print axioms actual_card_eq_reduced_degree
end ATK.BSDEllipticGenericFiber
