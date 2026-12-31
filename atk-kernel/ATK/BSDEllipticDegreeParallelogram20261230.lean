import ATK.BSDEllipticGenericFiber20261230
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.BSDEllipticDegreeParallelogram
open ATK.BSDEllipticGenericX ATK.BSDEllipticDominantCoordinate ATK.BSDEllipticTwoDivisible
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Polynomial identity follows from equality away from a finite exception set. -/
theorem polynomial_eq_of_cofinite_eval (a b : Polynomial K) (B : Set K)
    (hB : B.Finite) (h : ∀ z : K, z ∉ B → a.eval z=b.eval z) : a=b := by
  by_contra hne
  have hfin := (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hne)).union hB
  obtain ⟨z,hz⟩ := hfin.infinite_compl.nonempty
  have hzz := h z (fun hzB => hz (Or.inr hzB))
  apply hz
  left
  simp [IsRoot.def,hzz]

/-- If two primitive polynomial triples are rationally proportional, the scalar
is constant. This uses roots of the reduced scalar numerator and denominator,
not an assumed coprimality of any division polynomial. -/
theorem degree_eq_of_primitive_triples
    (A B C₀ T S D : Polynomial K) (hC : C₀≠0) (hD : D≠0)
    (hA : ∀ z : K, C₀.eval z=0 → A.eval z=0 → B.eval z≠0)
    (hT : ∀ z : K, D.eval z=0 → T.eval z=0 → S.eval z≠0)
    (hAT : A*D=T*C₀) (hBS : B*D=S*C₀) :
    A.natDegree=T.natDegree := by
  let r : RatFunc K := algebraMap K[X] (RatFunc K) D /
    algebraMap K[X] (RatFunc K) C₀
  have hc : r.num*C₀=D*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hC).mpr rfl
  have ha : r.num*A=T*r.denom := by
    apply mul_right_cancel₀ hC
    calc
      r.num*A*C₀ = A*(r.num*C₀) := by ring
      _ = A*(D*r.denom) := by rw [hc]
      _ = (A*D)*r.denom := by ring
      _ = (T*C₀)*r.denom := by rw [hAT]
      _ = T*r.denom*C₀ := by ring
  have hb : r.num*B=S*r.denom := by
    apply mul_right_cancel₀ hC
    calc
      r.num*B*C₀ = B*(r.num*C₀) := by ring
      _ = B*(D*r.denom) := by rw [hc]
      _ = (B*D)*r.denom := by ring
      _ = (S*C₀)*r.denom := by rw [hBS]
      _ = S*r.denom*C₀ := by ring
  have hnum : r.num≠0 := by
    intro hn
    apply mul_ne_zero hD r.denom_ne_zero
    rw [←hc,hn,zero_mul]
  have hnroot : ∀ z : K, r.num.eval z≠0 := by
    intro z hz
    have hden : r.denom.eval z≠0 := by
      intro hd
      obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
      have hh := congrArg (Polynomial.eval z) hab
      simp [hz,hd] at hh
    have hd := congrArg (Polynomial.eval z) hc
    have ht := congrArg (Polynomial.eval z) ha
    have hs := congrArg (Polynomial.eval z) hb
    simp only [eval_mul,hz,zero_mul] at hd ht hs
    have hd0 := (mul_eq_zero.mp hd.symm).resolve_right hden
    have ht0 := (mul_eq_zero.mp ht.symm).resolve_right hden
    have hs0 := (mul_eq_zero.mp hs.symm).resolve_right hden
    exact hT z hd0 ht0 hs0
  have hdroot : ∀ z : K, r.denom.eval z≠0 := by
    intro z hz
    have hn := hnroot z
    have hc' := congrArg (Polynomial.eval z) hc
    have ha' := congrArg (Polynomial.eval z) ha
    have hb' := congrArg (Polynomial.eval z) hb
    simp only [eval_mul,hz,mul_zero] at hc' ha' hb'
    exact hA z ((mul_eq_zero.mp hc').resolve_left hn)
      ((mul_eq_zero.mp ha').resolve_left hn) ((mul_eq_zero.mp hb').resolve_left hn)
  have hnd : r.num.natDegree=0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root r.num
      (by rw [degree_eq_natDegree hnum]; exact_mod_cast hn)
    exact hnroot z hz
  have hdd : r.denom.natDegree=0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast hn)
    exact hdroot z hz
  by_cases hzero : A=0
  · have ht : T=0 := (mul_eq_zero.mp (by simpa [hzero] using ha.symm)).resolve_right r.denom_ne_zero
    simp [hzero,ht]
  · have ht : T≠0 := by
      intro h
      exact mul_ne_zero hnum hzero (by simpa [h] using ha)
    have hh := congrArg Polynomial.natDegree ha
    rw [natDegree_mul hnum hzero,natDegree_mul ht r.denom_ne_zero,hnd,hdd] at hh
    omega

/-- The concrete reduced pair for the nth multiplication. The parameter k is
n−1, avoiding a fictitious coordinate for multiplication by zero. -/
noncomputable def coord (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (generic_all E k).p /
    algebraMap K[X] (RatFunc K) (generic_all E k).q

theorem coord_degree (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (coord E k).num.natDegree=(coord E k).denom.natDegree+1 := by
  have he := generic_all_intDegree E k
  change (coord E k).intDegree=1 at he
  unfold RatFunc.intDegree at he
  omega

theorem num_ne_zero (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (coord E k).num≠0 :=
  ne_zero_of_natDegree_gt (by rw [coord_degree]; omega : 0<(coord E k).num.natDegree)

theorem coord_den_ne_num (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) (hk : 0<k) :
    X*(coord E k).denom-(coord E k).num≠0 := by
  let r := coord E k
  have h := generic_all_reduced_leading E k
  change r.num.leadingCoeff=r.denom.leadingCoeff/((k+1:ℕ):K)^2 at h
  intro he
  have hnum : X*r.denom=r.num := sub_eq_zero.mp he
  have hlc := congrArg leadingCoeff hnum
  rw [leadingCoeff_mul,leadingCoeff_X,one_mul,h] at hlc
  have hn : ((k+1:ℕ):K)≠0 := by exact_mod_cast (by omega : k+1≠0)
  have hh : ((k+1:ℕ):K)^2≠1 := by exact_mod_cast (by nlinarith : (k+1)^2≠1)
  field_simp [hn] at hlc
  apply hh
  have hq := leadingCoeff_ne_zero.mpr r.denom_ne_zero
  apply mul_left_cancel₀ hq
  simpa using hlc

theorem reduced_eval_num_ne_of_denom_zero (r : RatFunc K) (z : K)
    (h : r.denom.eval z=0) : r.num.eval z≠0 := by
  intro hn
  obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
  have hh := congrArg (Polynomial.eval z) hab
  simp [h,hn] at hh

theorem primitive_pair (a b : RatFunc K) (z : K)
    (hC : (a.denom*b.denom).eval z=0)
    (hA : (a.num*b.num).eval z=0) :
    (a.num*b.denom+a.denom*b.num).eval z≠0 := by
  simp only [eval_mul,mul_eq_zero] at hC hA
  rcases hC with hC|hC
  · have ha := reduced_eval_num_ne_of_denom_zero a z hC
    rcases hA with hA|hA
    · exact (ha hA).elim
    · have hb : b.denom.eval z≠0 := fun h => reduced_eval_num_ne_of_denom_zero b z h hA
      simpa [hC,hA] using mul_ne_zero ha hb
  · have hb := reduced_eval_num_ne_of_denom_zero b z hC
    rcases hA with hA|hA
    · have ha : a.denom.eval z≠0 := fun h => reduced_eval_num_ne_of_denom_zero a z h hA
      simpa [hC,hA] using mul_ne_zero ha hb
    · exact (hb hA).elim

noncomputable def KummerD (b : RatFunc K) : Polynomial K := (X*b.denom-b.num)^2
noncomputable def KummerS (E : WeierstrassCurve K) (b : RatFunc K) : Polynomial K :=
    2*X*b.num*(X*b.denom+b.num)+C E.b₂*X*b.num*b.denom+
      C E.b₄*(X*b.denom+b.num)*b.denom+C E.b₆*b.denom^2
noncomputable def KummerT (E : WeierstrassCurve K) (b : RatFunc K) : Polynomial K :=
    X^2*b.num^2-C E.b₄*X*b.num*b.denom-
      C E.b₆*(X*b.denom+b.num)*b.denom-C E.b₈*b.denom^2

theorem primitive_kummer (E : WeierstrassCurve K) [E.IsElliptic] (b : RatFunc K)
    (z : K) (hD : (KummerD b).eval z=0) (hT : (KummerT E b).eval z=0) :
    (KummerS E b).eval z≠0 := by
  intro hS
  let v : Fin 3 → K := ![z*b.num.eval z,z*b.denom.eval z+b.num.eval z,b.denom.eval z]
  have hv : v≠0 := by
    intro he
    have hq := congrFun he 2
    have hp := congrFun he 1
    simp [v] at hq
    simp [v,hq] at hp
    exact reduced_eval_num_ne_of_denom_zero b z hq hp
  apply E.addSubMap_ne_zero hv
  ext i
  fin_cases i
  · simp [WeierstrassCurve.addSubMap,v,KummerT] at hT ⊢
    linear_combination hT
  · simp [WeierstrassCurve.addSubMap,v,KummerS] at hS ⊢
    linear_combination hS
  · simp [WeierstrassCurve.addSubMap,v,KummerD] at hD ⊢
    linear_combination (z*b.denom.eval z-b.num.eval z)*hD

/-- The top coefficient of T is nonzero; this controls the degree without
assuming that the Kummer triple is free of cancellation. -/
theorem KummerT_degree (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (KummerT E (coord E k)).natDegree=2*(coord E k).num.natDegree+2 := by
  let b := coord E k
  let d := b.denom.natDegree
  let B := b.denom.leadingCoeff
  let A := b.num.leadingCoeff
  have hA : A≠0 := leadingCoeff_ne_zero.mpr (num_ne_zero E k)
  have hp : Head b.num (d+1) A := by
    have h := coord_degree E k
    change b.num.natDegree=d+1 at h
    exact ⟨h.le,by rw [←h]; rfl⟩
  have hq : Head b.denom d B := ⟨le_rfl,rfl⟩
  have hx2 : Head (X^2 : Polynomial K) 2 1 := by
    rw [pow_two]
    simpa using (head_X (K:=K)).mul head_X
  have ht1 : Head (X^2*b.num^2) (2*d+4) (A^2) := by
    rw [pow_two b.num,pow_two A]
    convert hx2.mul (hp.mul hp) using 1 <;> ring
  have hxq : Head (X*b.denom) (d+1) B := by
    convert head_X.mul hq using 1 <;> ring
  have hxqp := hxq.add hp
  have ht2 : Head (C E.b₄*X*b.num*b.denom) (2*d+2) (E.b₄*A*B) := by
    convert (((head_C E.b₄).mul head_X).mul hp).mul hq using 1 <;> ring
  have ht3 : Head (C E.b₆*(X*b.denom+b.num)*b.denom) (2*d+1)
      (E.b₆*(B+A)*B) := by
    convert ((head_C E.b₆).mul hxqp).mul hq using 1 <;> ring
  have ht4 : Head (C E.b₈*b.denom^2) (2*d) (E.b₈*B*B) := by
    rw [pow_two]
    convert (head_C E.b₈).mul (hq.mul hq) using 1 <;> ring
  have ht : Head (KummerT E b) (2*d+4) (A^2) := by
    unfold KummerT
    simpa only [sub_zero] using
      (((ht1.sub (ht2.raise (by omega : 2*d+2<2*d+4))).sub
        (ht3.raise (by omega : 2*d+1<2*d+4))).sub (ht4.raise (by omega : 2*d<2*d+4)))
  change (KummerT E b).natDegree=2*b.num.natDegree+2
  rw [ht.degree (pow_ne_zero _ hA),coord_degree]
  rfl

noncomputable def coordBad (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) : Set K :=
    (generic_all E k).bad ∪ {z : K | (generic_all E k).q.IsRoot z} ∪
      {z : K | (coord E k).denom.IsRoot z}

theorem coordBad_finite (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (coordBad E k).Finite := by
  exact (((generic_all E k).bad_finite.union
    (Polynomial.finite_setOfPred_isRoot (generic_all E k).q_ne)).union
      (Polynomial.finite_setOfPred_isRoot (coord E k).denom_ne_zero))

theorem reduced_coord_law (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ)
    (z w : K) (h : E.toAffine.Nonsingular z w) (hz : z∉coordBad E k) :
    ((k+1) • Point.some z w h).xRep =
      ![(coord E k).num.eval z/(coord E k).denom.eval z,1] := by
  let g := generic_all E k
  let r := coord E k
  have hb : z∉g.bad := fun hh => hz (Or.inl (Or.inl hh))
  have hq : g.q.eval z≠0 := fun hh => hz (Or.inl (Or.inr hh))
  have hd : r.denom.eval z≠0 := fun hh => hz (Or.inr hh)
  have hc : r.num*g.q=g.p*r.denom := (RatFunc.num_mul_eq_mul_denom_iff g.q_ne).mpr rfl
  have he := congrArg (Polynomial.eval z) hc
  simp only [Polynomial.eval_mul] at he
  change ((k+1) • Point.some z w h).xRep=![r.num.eval z/r.denom.eval z,1]
  rw [(div_eq_div_iff hd hq).mpr he]
  exact g.law z w h hb hq

/-- Cross-products follow from the native Kummer addition-subtraction map at
all x outside a finite set. Polynomial identity then follows over K itself. -/
theorem cross_kummer (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    let a := coord E k
    let b := coord E (k+1)
    let c := coord E (k+2)
    (a.num*c.num)*KummerD b = KummerT E b*(a.denom*c.denom) ∧
    (a.num*c.denom+a.denom*c.num)*KummerD b = KummerS E b*(a.denom*c.denom) := by
  classical
  dsimp only
  let a := coord E k
  let b := coord E (k+1)
  let c := coord E (k+2)
  let B := coordBad E k ∪ coordBad E (k+1) ∪ coordBad E (k+2)
  have hB : B.Finite := ((coordBad_finite E k).union
    (coordBad_finite E (k+1))).union (coordBad_finite E (k+2))
  have h_eval : ∀ z : K, z∉B →
      ((a.num*c.num)*KummerD b).eval z = (KummerT E b*(a.denom*c.denom)).eval z ∧
      ((a.num*c.denom+a.denom*c.num)*KummerD b).eval z =
        (KummerS E b*(a.denom*c.denom)).eval z := by
    intro z hz
    have hza : z∉coordBad E k := fun h => hz (Or.inl (Or.inl h))
    have hzb : z∉coordBad E (k+1) := fun h => hz (Or.inl (Or.inr h))
    have hzc : z∉coordBad E (k+2) := fun h => hz (Or.inr h)
    have hda : a.denom.eval z≠0 := fun h => hza (Or.inr h)
    have hdb : b.denom.eval z≠0 := fun h => hzb (Or.inr h)
    have hdc : c.denom.eval z≠0 := fun h => hzc (Or.inr h)
    obtain ⟨w,hw⟩ := exists_affine_point E z
    let P : E.toAffine.Point := Point.some z w hw
    let Q : E.toAffine.Point := (k+2) • P
    have hP : P.xRep=![z,1] := Point.xRep_some hw
    have ha : ((k+1) • P).xRep=![a.num.eval z/a.denom.eval z,1] :=
      reduced_coord_law E k z w hw hza
    have hb : Q.xRep=![b.num.eval z/b.denom.eval z,1] :=
      reduced_coord_law E (k+1) z w hw hzb
    have hc : ((k+3) • P).xRep=![c.num.eval z/c.denom.eval z,1] :=
      reduced_coord_law E (k+2) z w hw hzc
    have hplus : P+Q=(k+3) • P := by
      calc
        P+Q=Q+P := add_comm _ _
        _ = (k+3) • P := by simp only [Q,show k+3=(k+2)+1 by omega,add_nsmul,one_nsmul]
    have hminus : P-Q= -((k+1) • P) := by
      dsimp [Q]
      rw [show k+2=(k+1)+1 by omega,add_nsmul,one_nsmul]
      abel
    obtain ⟨t,ht,hrel⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
    rw [hplus,hminus,Point.sym2x_neg_right,Point.sym2x_eq,hc,ha,Point.sym2x_eq,hP,hb] at hrel
    have h0 := congrFun hrel 0
    have h1 := congrFun hrel 1
    have h2 := congrFun hrel 2
    simp [WeierstrassCurve.addSubMap,smul_eq_mul] at h0 h1 h2
    have hh0 : t*(c.num.eval z/c.denom.eval z)*(a.num.eval z/a.denom.eval z) =
        ((KummerT E b).eval z)/(b.denom.eval z)^2 := by
      rw [mul_assoc,h0]
      simp [KummerT]
      field_simp [hdb]
      <;> ring
    have hh1 : t*(c.num.eval z/c.denom.eval z+a.num.eval z/a.denom.eval z) =
        ((KummerS E b).eval z)/(b.denom.eval z)^2 := by
      rw [h1]
      simp [KummerS]
      field_simp [hdb]
      <;> ring
    have hh2 : t=((KummerD b).eval z)/(b.denom.eval z)^2 := by
      rw [h2]
      simp [KummerD]
      field_simp [hdb]
      <;> ring
    rw [hh2] at hh0 hh1
    constructor
    · simp only [eval_mul]
      field_simp [hda,hdb,hdc] at hh0
      linear_combination hh0
    · simp only [eval_mul,eval_add]
      field_simp [hda,hdb,hdc] at hh1
      linear_combination hh1
  exact ⟨polynomial_eq_of_cofinite_eval _ _ B hB (fun z hz => (h_eval z hz).1),
    polynomial_eq_of_cofinite_eval _ _ B hB (fun z hz => (h_eval z hz).2)⟩

/-- Exact parallelogram law for the degrees of the concrete reduced multiplication
coordinates; the two homogeneous triples are primitive by the curve discriminant. -/
theorem degree_parallelogram (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (coord E k).num.natDegree+(coord E (k+2)).num.natDegree =
      2*(coord E (k+1)).num.natDegree+2 := by
  let a := coord E k
  let b := coord E (k+1)
  let c := coord E (k+2)
  have h := cross_kummer E k
  change (a.num*c.num)*KummerD b=KummerT E b*(a.denom*c.denom) ∧
    (a.num*c.denom+a.denom*c.num)*KummerD b=KummerS E b*(a.denom*c.denom) at h
  have hD : KummerD b≠0 := pow_ne_zero _ (coord_den_ne_num E (k+1) (by omega))
  have he := degree_eq_of_primitive_triples (a.num*c.num)
    (a.num*c.denom+a.denom*c.num) (a.denom*c.denom)
    (KummerT E b) (KummerS E b) (KummerD b)
    (mul_ne_zero a.denom_ne_zero c.denom_ne_zero) hD
    (primitive_pair a c) (primitive_kummer E b) h.1 h.2
  rw [natDegree_mul (num_ne_zero E k) (num_ne_zero E (k+2))] at he
  exact he.trans (KummerT_degree E (k+1))

theorem degree_one (E : WeierstrassCurve K) [E.IsElliptic] :
    (coord E 0).num.natDegree=1 := by
  change (RatFunc.num (algebraMap K[X] (RatFunc K) X /
    algebraMap K[X] (RatFunc K) 1)).natDegree=1
  rw [map_one,div_one,RatFunc.num_algebraMap,natDegree_X]

theorem degree_two (E : WeierstrassCurve K) [E.IsElliptic] :
    (coord E 1).num.natDegree=4 := by
  have h := ATK.BSDEllipticGenericFiber.actual_card_eq_reduced_degree E 1
  change Nat.card {Q : E.toAffine.Point // 2 • Q=0}=(coord E 1).num.natDegree at h
  have h2 := ATK.BSDEllipticTwoTorsionCardinality.card_twoPowerTorsion E 1
  change Nat.card {Q : E.toAffine.Point // 2 • Q=0}=4 at h2
  exact h.symm.trans h2

/-- The two initial degrees and the exact parallelogram recurrence imply the
square law for every index, not just the tested small integers or primes. -/
theorem degree_square (E : WeierstrassCurve K) [E.IsElliptic] :
    ∀ k : ℕ, (coord E k).num.natDegree=(k+1)^2
  | 0 => degree_one E
  | 1 => degree_two E
  | k+2 => by
    have h := degree_parallelogram E k
    rw [degree_square E k,degree_square E (k+1)] at h
    nlinarith

/-- Native geometric torsion-cardinality theorem for all positive n, in
characteristic zero and over every algebraically closed field.
No BSD, degree-of-isogeny hypothesis, or individual prime verification. -/
theorem card_all_torsion_square (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) :
    Nat.card {Q : E.toAffine.Point // n • Q=0}=n^2 := by
  cases n with
  | zero => contradiction
  | succ k =>
    have h := ATK.BSDEllipticGenericFiber.actual_card_eq_reduced_degree E k
    change Nat.card {Q : E.toAffine.Point // (k+1) • Q=0}=(coord E k).num.natDegree at h
    exact h.trans (degree_square E k)

/-- Every actual division fibre has precisely n² points. -/
theorem card_all_division_fibres_square (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) (P : E.toAffine.Point) :
    Nat.card {Q : E.toAffine.Point // n • Q=P}=n^2 := by
  obtain ⟨Q,hQ⟩ := all_n_divisible E n hn P
  let e := ATK.BSDEllipticTwoTorsionCardinality.fiberEquivLayer E.toAffine.Point n P Q hQ
  exact (Nat.card_congr e).trans (card_all_torsion_square E n hn)

set_option pp.fullNames true
#print axioms polynomial_eq_of_cofinite_eval
#print axioms degree_eq_of_primitive_triples
#print axioms coord_degree
#print axioms num_ne_zero
#print axioms coord_den_ne_num
#print axioms reduced_eval_num_ne_of_denom_zero
#print axioms primitive_pair
#print axioms primitive_kummer
#print axioms KummerT_degree
#print axioms coordBad_finite
#print axioms reduced_coord_law
#print axioms cross_kummer
#print axioms degree_parallelogram
#print axioms degree_one
#print axioms degree_two
#print axioms degree_square
#print axioms card_all_torsion_square
#print axioms card_all_division_fibres_square
end ATK.BSDEllipticDegreeParallelogram
