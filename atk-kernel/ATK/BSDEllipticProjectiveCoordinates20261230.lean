import ATK.BSDEllipticDegreeParallelogram20261230
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticProjectiveCoordinates
open ATK.BSDEllipticDegreeParallelogram ATK.BSDEllipticTwoDivisible
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Scale equality keeps the vector, including its infinity coordinate. -/
def ScaleEq {ι : Type*} (u v : ι → K) : Prop :=
  ∃ c : K, c≠0 ∧ c • u=v

theorem ScaleEq.symm {ι : Type*} {u v : ι → K} (h : ScaleEq u v) : ScaleEq v u := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [smul_smul,inv_mul_cancel₀ hc,one_smul]⟩

theorem ScaleEq.trans {ι : Type*} {u v w : ι → K} (h : ScaleEq u v)
    (h' : ScaleEq v w) : ScaleEq u w := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,h⟩ := h'
  exact ⟨b*a,mul_ne_zero hb ha,by simpa [smul_smul] using h⟩

theorem ScaleEq.of_cross {ι : Type*} {u v : ι → K} (hu : u≠0) (hv : v≠0)
    (h : ∀ i j, u i*v j=v i*u j) : ScaleEq u v := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, u i≠0 := by
    by_contra! hzero
    exact hu (funext hzero)
  have hvi : v i≠0 := by
    intro hi'
    apply hv
    funext j
    have hh := h i j
    rw [hi',zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi
  refine ⟨v i/u i,div_ne_zero hvi hi,?_⟩
  funext j
  change v i/u i*u j=v j
  -- rearrange the scalar identity directly
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hi).mpr (by simpa [mul_comm] using (h i j).symm)

def symVec (a b : Fin 2 → K) : Fin 3 → K :=
    ![a 0*b 0,a 0*b 1+a 1*b 0,a 1*b 1]

theorem symVec_smul_left (c : K) (a b : Fin 2 → K) :
    symVec (c • a) b=c • symVec a b := by
  ext i
  fin_cases i <;> simp [symVec,smul_eq_mul] <;> ring

theorem symVec_smul_right (c : K) (a b : Fin 2 → K) :
    symVec a (c • b)=c • symVec a b := by
  ext i
  fin_cases i <;> simp [symVec,smul_eq_mul] <;> ring

theorem symVec_ne_zero (a b : Fin 2 → K) (ha : a≠0) (hb : b≠0) :
    symVec a b≠0 := by
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp [symVec] at h0 h1 h2
  by_cases ha0 : a 0=0
  · have ha1 : a 1≠0 := by
      intro h
      apply ha
      ext i
      fin_cases i <;> assumption
    apply hb
    ext i
    fin_cases i
    · have h : a 1*b 0=0 := by simpa [ha0] using h1
      exact (mul_eq_zero.mp h).resolve_left ha1
    · exact h2.resolve_left ha1
  · have hb0 := h0.resolve_left ha0
    apply hb
    ext i
    fin_cases i
    · exact hb0
    · have h : a 0*b 1=0 := by simpa [hb0] using h1
      exact (mul_eq_zero.mp h).resolve_left ha0

theorem symVec_injective_left (b : Fin 2 → K) (hb : b≠0) :
    Function.Injective (fun a => symVec a b) := by
  intro a c he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp [symVec] at h0 h1 h2
  by_cases hb0 : b 0=0
  · have hb1 : b 1≠0 := by
      intro h
      apply hb
      ext i
      fin_cases i <;> assumption
    have hA1 := h2.resolve_right hb1
    have hA0 : a 0=c 0 := mul_right_cancel₀ hb1 (by simpa [hb0] using h1)
    ext i
    fin_cases i <;> assumption
  · have hA0 := h0.resolve_right hb0
    have hA1 : a 1=c 1 := by
      apply mul_right_cancel₀ hb0
      rw [hA0] at h1
      exact add_left_cancel h1
    ext i
    fin_cases i <;> assumption

theorem symVec_scale_cancel (a b c d : Fin 2 → K) (hb : b≠0)
    (hbd : ScaleEq b d) (h : ScaleEq (symVec a b) (symVec c d)) :
    ScaleEq a c := by
  obtain ⟨s,hs,rfl⟩ := hbd
  obtain ⟨t,ht,h⟩ := h
  rw [symVec_smul_right] at h
  refine ⟨s⁻¹*t,mul_ne_zero (inv_ne_zero hs) ht,?_⟩
  apply symVec_injective_left b hb
  change symVec ((s⁻¹*t) • a) b=symVec c b
  rw [symVec_smul_left]
  calc
    (s⁻¹*t) • symVec a b = s⁻¹ • (t • symVec a b) := by rw [smul_smul]
    _ = s⁻¹ • (s • symVec c b) := by rw [h]
    _ = symVec c b := by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]

noncomputable def evalPair (r : RatFunc K) (z : K) : Fin 2 → K :=
  ![r.num.eval z,r.denom.eval z]

theorem evalPair_ne_zero (r : RatFunc K) (z : K) : evalPair r z≠0 := by
  intro he
  have hp := congrFun he 0
  have hq := congrFun he 1
  simp [evalPair] at hp hq
  exact reduced_eval_num_ne_of_denom_zero r z hq hp

/-- The Kummer polynomial triple is projectively equal to the product pair
of neighbouring coordinates at every x, including exceptional values. -/
theorem cross_kummer_all (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) (z : K) :
    ScaleEq (![ (KummerT E (coord E (k+1))).eval z,
      (KummerS E (coord E (k+1))).eval z,(KummerD (coord E (k+1))).eval z] : Fin 3 → K)
      (symVec (evalPair (coord E (k+2)) z) (evalPair (coord E k) z)) := by
  let a := coord E k
  let b := coord E (k+1)
  let c := coord E (k+2)
  let A := a.num*c.num
  let B := a.num*c.denom+a.denom*c.num
  let C₀ := a.denom*c.denom
  let T := KummerT E b
  let S := KummerS E b
  let D := KummerD b
  have h := cross_kummer E k
  change A*D=T*C₀ ∧ B*D=S*C₀ at h
  have hD : D≠0 := pow_ne_zero _ (coord_den_ne_num E (k+1) (by omega))
  have hAB : A*S=B*T := by
    apply mul_right_cancel₀ (mul_ne_zero hD (mul_ne_zero a.denom_ne_zero c.denom_ne_zero))
    linear_combination S*C₀*h.1-T*C₀*h.2
  have hT : (![T.eval z,S.eval z,D.eval z] : Fin 3 → K) ≠ 0 := by
    intro he
    have ht := congrFun he 0
    have hs := congrFun he 1
    have hd := congrFun he 2
    simp at ht hs hd
    exact primitive_kummer E b z hd ht hs
  have hpair := symVec_ne_zero (evalPair c z) (evalPair a z)
    (evalPair_ne_zero c z) (evalPair_ne_zero a z)
  have hpairEq : symVec (evalPair c z) (evalPair a z) =
      ![A.eval z,B.eval z,C₀.eval z] := by
    ext i
    fin_cases i <;> simp [symVec,evalPair,A,B,C₀] <;> ring
  rw [hpairEq] at hpair
  change ScaleEq (![T.eval z,S.eval z,D.eval z] : Fin 3 → K)
    (symVec (evalPair c z) (evalPair a z))
  rw [hpairEq]
  apply ScaleEq.of_cross hT hpair
  have e1 := congrArg (Polynomial.eval z) h.1
  have e2 := congrArg (Polynomial.eval z) h.2
  have e3 := congrArg (Polynomial.eval z) hAB
  simp only [eval_mul] at e1 e2 e3
  intro i j
  fin_cases i <;> fin_cases j
  · exact mul_comm _ _
  · change T.eval z*B.eval z=A.eval z*S.eval z
    linear_combination -e3
  · change T.eval z*C₀.eval z=A.eval z*D.eval z
    linear_combination -e1
  · change S.eval z*A.eval z=B.eval z*T.eval z
    linear_combination e3
  · exact mul_comm _ _
  · change S.eval z*C₀.eval z=B.eval z*D.eval z
    linear_combination -e2
  · change D.eval z*A.eval z=C₀.eval z*T.eval z
    linear_combination e1
  · change D.eval z*B.eval z=C₀.eval z*S.eval z
    linear_combination e2
  · exact mul_comm _ _

theorem addSubMap_scale (E : WeierstrassCurve K) (t : K) (v : Fin 3 → K) :
    (fun i => (E.addSubMap i).eval (t • v)) =
      t^2 • (fun i => (E.addSubMap i).eval v) := by
  ext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,smul_eq_mul] <;> ring

theorem Kummer_eval_map (E : WeierstrassCurve K) (b : RatFunc K) (z : K) :
    (fun i => (E.addSubMap i).eval (symVec ![z,1] (evalPair b z))) =
      ![(KummerT E b).eval z,(KummerS E b).eval z,(KummerD b).eval z] := by
  ext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,symVec,evalPair,
    KummerT,KummerS,KummerD] <;> ring

theorem exact_coord_one (E : WeierstrassCurve K) [E.IsElliptic]
    (z w : K) (h : E.toAffine.Nonsingular z w) :
    ScaleEq ((1:ℕ) • Point.some z w h).xRep (evalPair (coord E 0) z) := by
  have hr : coord E 0=algebraMap K[X] (RatFunc K) X := by
    change algebraMap K[X] (RatFunc K) X / algebraMap K[X] (RatFunc K) 1=_
    simp
  refine ⟨1,one_ne_zero,?_⟩
  rw [hr]
  simp [evalPair,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,Point.xRep_some]

theorem exact_coord_two (E : WeierstrassCurve K) [E.IsElliptic]
    (z w : K) (h : E.toAffine.Nonsingular z w) :
    ScaleEq ((2:ℕ) • Point.some z w h).xRep (evalPair (coord E 1) z) := by
  let r := coord E 1
  let p := E.Φ 2
  let q := E.ΨSq 2
  have hq : q≠0 := E.ΨSq_ne_zero (by norm_num : ((2:ℤ):K)≠0)
  have hcross : r.num*q=p*r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have he := congrArg (Polynomial.eval z) hcross
  simp only [eval_mul] at he
  have hpe : p.eval z = doubleNum E z := by
    simp [p,E.Φ_two,E.ΨSq_two,Ψ₂Sq,doubleNum]
  have hqe : q.eval z = doubleDen E z := by
    simp [q,E.ΨSq_two,Ψ₂Sq,doubleDen]
  rw [hpe,hqe] at he
  change ScaleEq ((2:ℕ) • Point.some z w h).xRep (evalPair r z)
  by_cases hdd : doubleDen E z=0
  · have hpn := double_denominator_not_common_zero h hdd
    have hd : r.denom.eval z=0 := by
      rw [hdd,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hpn
    have hp := reduced_eval_num_ne_of_denom_zero r z hd
    have hw0 : 2*w+E.a₁*z+E.a₃=0 := by
      by_contra hh
      exact pow_ne_zero 2 hh ((doubleDen_eq_square h.1).trans hdd)
    have hw' : w=E.toAffine.negY z w := by
      rw [WeierstrassCurve.Affine.negY]
      linear_combination hw0
    refine ⟨r.num.eval z,hp,?_⟩
    rw [two_nsmul,Point.add_self_of_Y_eq hw',Point.xRep_zero]
    ext i
    fin_cases i <;> simp [evalPair,hd,smul_eq_mul]
  · have hd : r.denom.eval z≠0 := by
      intro hn
      have hp := reduced_eval_num_ne_of_denom_zero r z hn
      rw [hn,mul_zero] at he
      exact mul_ne_zero hp hdd he
    have hqr : q.eval z≠0 := by rwa [hqe]
    have law := ATK.BSDEllipticFiniteTorsion.double_coordinate E z w h hqr
    have hratio : p.eval z/q.eval z=r.num.eval z/r.denom.eval z := by
      apply (div_eq_div_iff hqr hd).mpr
      rw [hpe,hqe]
      exact he.symm
    change ScaleEq ((2:ℕ) • Point.some z w h).xRep (evalPair r z)
    refine ⟨r.denom.eval z,hd,?_⟩
    rw [law,hratio]
    ext i
    fin_cases i <;> simp [evalPair,smul_eq_mul,hd]
    field_simp [hd]

/-- Generic coordinates are faithful on *all* affine points. This uses the
native addition/subtraction map even when one of the multiples is infinity. -/
theorem exact_coord_all (E : WeierstrassCurve K) [E.IsElliptic]
    (z w : K) (h : E.toAffine.Nonsingular z w) :
    ∀ k : ℕ, ScaleEq ((k+1) • Point.some z w h).xRep (evalPair (coord E k) z)
  | 0 => exact_coord_one E z w h
  | 1 => exact_coord_two E z w h
  | k+2 => by
    let P : E.toAffine.Point := Point.some z w h
    let Q : E.toAffine.Point := (k+2) • P
    let a := coord E k
    let b := coord E (k+1)
    let c := coord E (k+2)
    have ha : ScaleEq ((k+1) • P).xRep (evalPair a z) := exact_coord_all E z w h k
    have hb : ScaleEq Q.xRep (evalPair b z) := exact_coord_all E z w h (k+1)
    obtain ⟨t,ht,htq⟩ := hb
    have hp : P.xRep=![z,1] := Point.xRep_some h
    have hplus : P+Q=(k+3) • P := by
      calc
        P+Q=Q+P := add_comm _ _
        _=(k+3) • P := by simp only [Q,show k+3=(k+2)+1 by omega,add_nsmul,one_nsmul]
    have hminus : P-Q= -((k+1) • P) := by dsimp [Q]; rw [show k+2=(k+1)+1 by omega,add_nsmul,one_nsmul]; abel
    obtain ⟨s,hs,hsym⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
    rw [hplus,hminus,Point.sym2x_neg_right] at hsym
    change s • symVec ((k+3) • P).xRep ((k+1) • P).xRep =
        (fun i => (E.addSubMap i).eval (symVec P.xRep Q.xRep)) at hsym
    have he : (t^2*s) • symVec ((k+3) • P).xRep ((k+1) • P).xRep =
      ![(KummerT E b).eval z,(KummerS E b).eval z,(KummerD b).eval z] := by
      rw [←smul_smul,hsym,←addSubMap_scale,←symVec_smul_right,htq,hp,Kummer_eval_map]
    have hsc : ScaleEq (symVec ((k+3) • P).xRep ((k+1) • P).xRep)
      (symVec (evalPair c z) (evalPair a z)) :=
      (show ScaleEq _ _ from ⟨t^2*s,mul_ne_zero (pow_ne_zero _ ht) hs,he⟩).trans
        (cross_kummer_all E k z)
    exact symVec_scale_cancel _ _ _ _ (Point.xRep_ne_zero _) ha hsc

/-- The denominator of the actual reduced multiplication map characterizes
nonzero geometric n-torsion exactly, not merely generically. -/
theorem actual_torsion_iff_denom_root (E : WeierstrassCurve K) [E.IsElliptic]
    (k : ℕ) (z w : K) (h : E.toAffine.Nonsingular z w) :
    (k+1) • Point.some z w h = 0 ↔ (coord E k).denom.IsRoot z := by
  obtain ⟨t,ht,he⟩ := exact_coord_all E z w h k
  constructor
  · intro hzero
    have hh := congrFun he 1
    simpa [hzero,Point.xRep_zero,evalPair,smul_eq_mul,IsRoot.def] using hh.symm
  · intro hz
    change (coord E k).denom.eval z=0 at hz
    have hh := congrFun he 1
    have h1 : (((k+1) • Point.some z w h).xRep 1)=0 := by
      have he' : t * (((k+1) • Point.some z w h).xRep 1)=0 := by
        simpa [evalPair,smul_eq_mul,hz] using hh
      exact (mul_eq_zero.mp he').resolve_left ht
    generalize hm : (k+1) • Point.some z w h = R at *
    cases R with
    | zero => rfl
    | some x y hr => simp [Point.xRep_some] at h1

set_option pp.fullNames true
#print axioms ScaleEq.of_cross
#print axioms symVec_ne_zero
#print axioms symVec_injective_left
#print axioms symVec_scale_cancel
#print axioms evalPair_ne_zero
#print axioms cross_kummer_all
#print axioms addSubMap_scale
#print axioms Kummer_eval_map
#print axioms exact_coord_one
#print axioms exact_coord_two
#print axioms exact_coord_all
#print axioms actual_torsion_iff_denom_root
end ATK.BSDEllipticProjectiveCoordinates
