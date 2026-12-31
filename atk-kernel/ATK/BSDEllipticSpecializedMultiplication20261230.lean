import ATK.BSDEllipticKummerGoodReduction20261230
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticSpecializedMultiplication
open ATK.BSDEllipticIntegralCoordinates ATK.BSDEllipticKummerGoodReduction
open ATK.BSDEllipticProjectiveCoordinates
variable {K : Type*} [Field K]
theorem symVec_smul_left (c : K) (a b : Fin 2 → K) :
    symVec (c • a) b=c • symVec a b := by
  ext i
  fin_cases i <;> simp [symVec,smul_eq_mul] <;> ring

theorem symVec_smul_right (c : K) (a b : Fin 2 → K) :
    symVec a (c • b)=c • symVec a b := by
  ext i
  fin_cases i <;> simp [symVec,smul_eq_mul] <;> ring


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


theorem addSubMap_scale (E : WeierstrassCurve K) (t : K) (v : Fin 3 → K) :
    (fun i => (E.addSubMap i).eval (t • v)) =
      t^2 • (fun i => (E.addSubMap i).eval v) := by
  ext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,smul_eq_mul] <;> ring


theorem Kummer_eval_map_any (E : WeierstrassCurve K) (p q : K[X]) (z : K) :
    (fun i => (E.addSubMap i).eval (symVec ![z,1] ![p.eval z,q.eval z])) =
      ![(kumT E p q).eval z,(kumS E p q).eval z,(kumD p q).eval z] := by
  ext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,symVec,kumT,kumS,kumD] <;> ring

variable {R L : Type*} [CommRing R] [Field L]
variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

noncomputable def specPair (g : R →+* L) (E : WeierstrassCurve R) (k : ℕ)
    (z : L) : Fin 2 → L :=
  ![((integralPair E k).1.map g).eval z,((integralPair E k).2.map g).eval z]

/-- Exact specialized Kummer identity in any residue characteristic. -/
theorem specialized_kummer (f : R →+* F) (hf : Function.Injective f)
    (g : R →+* L) (E : WeierstrassCurve R) [(E.map f).IsElliptic] (k : ℕ) (z : L) :
    (fun i => ((E.map g).addSubMap i).eval (symVec ![z,1] (specPair g E (k+1) z))) =
      symVec (specPair g E (k+2) z) (specPair g E k z) := by
  let a := integralPair E k
  let b := integralPair E (k+1)
  let c := integralPair E (k+2)
  have h := integral_kummer f hf E k
  change kumT E b.1 b.2=a.1*c.1 ∧ kumS E b.1 b.2=a.1*c.2+a.2*c.1 ∧ kumD b.1 b.2=a.2*c.2 at h
  have hT := congrArg (Polynomial.map g) h.1
  have hS := congrArg (Polynomial.map g) h.2.1
  have hD := congrArg (Polynomial.map g) h.2.2
  rw [kumT_map_any,Polynomial.map_mul] at hT
  rw [kumS_map_any,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at hS
  rw [kumD_map_any,Polynomial.map_mul] at hD
  change (fun i => ((E.map g).addSubMap i).eval (symVec ![z,1] ![(b.1.map g).eval z,(b.2.map g).eval z])) =
    symVec ![(c.1.map g).eval z,(c.2.map g).eval z] ![(a.1.map g).eval z,(a.2.map g).eval z]
  rw [Kummer_eval_map_any,hT,hS,hD]
  ext i
  fin_cases i <;> simp [symVec] <;> ring

theorem specialized_one (g : R →+* L) (E : WeierstrassCurve R)
    (z w : L) (h : (E.map g).toAffine.Nonsingular z w) :
    ScaleEq ((1:ℕ) • Point.some z w h).xRep (specPair g E 0 z) := by
  exact ⟨1,one_ne_zero,by simp [specPair,integralPair,Point.xRep_some]⟩

theorem specialized_two (g : R →+* L) (E : WeierstrassCurve R)
    (z w : L) (h : (E.map g).toAffine.Nonsingular z w) :
    ScaleEq ((2:ℕ) • Point.some z w h).xRep (specPair g E 1 z) := by
  classical
  let W := E.map g
  let P : W.toAffine.Point := Point.some z w h
  obtain ⟨t,ht,he⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P P
  rw [sub_self,Point.addSubMap_sym2x_some_self] at he
  change t • symVec (P+P).xRep (0 : W.toAffine.Point).xRep =
    ![z^4-W.b₄*z^2-2*W.b₆*z-W.b₈,4*z^3+W.b₂*z^2+2*W.b₄*z+W.b₆,0] at he
  rw [Point.xRep_zero] at he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [symVec,smul_eq_mul] at h0 h1
  refine ⟨t,ht,?_⟩
  change t • ((2:ℕ) • P).xRep=_
  rw [two_nsmul]
  have hp : (specPair g E 1 z) =
      ![z^4-W.b₄*z^2-2*W.b₆*z-W.b₈,4*z^3+W.b₂*z^2+2*W.b₄*z+W.b₆] := by
    ext i
    fin_cases i <;> simp [specPair,integralPair,←WeierstrassCurve.map_Φ,←WeierstrassCurve.map_ΨSq,
      WeierstrassCurve.Φ_two,WeierstrassCurve.ΨSq_two,WeierstrassCurve.Ψ₂Sq,W,map_ofNat] <;> ring
  rw [hp]
  ext i
  fin_cases i <;> simp [smul_eq_mul] <;> assumption

/-- The reduced integral pair computes the actual residual [n] map everywhere,
including denominators that vanish and all residue characteristics. -/
theorem specialized_coordinate_all (f : R →+* F) (hf : Function.Injective f)
    (g : R →+* L) (E : WeierstrassCurve R) [(E.map f).IsElliptic]
    (z w : L) (h : (E.map g).toAffine.Nonsingular z w) :
    ∀ k : ℕ, ScaleEq ((k+1) • Point.some z w h).xRep (specPair g E k z)
  | 0 => specialized_one g E z w h
  | 1 => specialized_two g E z w h
  | k+2 => by
    classical
    let W := E.map g
    let P : W.toAffine.Point := Point.some z w h
    let Q : W.toAffine.Point := (k+2) • P
    have ha : ScaleEq ((k+1) • P).xRep (specPair g E k z) :=
      specialized_coordinate_all f hf g E z w h k
    have hb : ScaleEq Q.xRep (specPair g E (k+1) z) :=
      specialized_coordinate_all f hf g E z w h (k+1)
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
        (fun i => (W.addSubMap i).eval (symVec P.xRep Q.xRep)) at hsym
    have he : (t^2*s) • symVec ((k+3) • P).xRep ((k+1) • P).xRep =
        symVec (specPair g E (k+2) z) (specPair g E k z) := by
      rw [←smul_smul,hsym,←addSubMap_scale,←symVec_smul_right,htq,hp]
      exact specialized_kummer f hf g E k z
    have hsc : ScaleEq (symVec ((k+3) • P).xRep ((k+1) • P).xRep)
      (symVec (specPair g E (k+2) z) (specPair g E k z)) :=
      ⟨t^2*s,mul_ne_zero (pow_ne_zero _ ht) hs,he⟩
    exact symVec_scale_cancel _ _ _ _ (Point.xRep_ne_zero _) ha hsc

/-- Direct specialization criterion for nonzero residual torsion. -/
theorem specialized_torsion_iff (f : R →+* F) (hf : Function.Injective f)
    (g : R →+* L) (E : WeierstrassCurve R) [(E.map f).IsElliptic]
    (k : ℕ) (z w : L) (h : (E.map g).toAffine.Nonsingular z w) :
    (k+1) • Point.some z w h=0 ↔ ((integralPair E k).2.map g).eval z=0 := by
  obtain ⟨t,ht,he⟩ := specialized_coordinate_all f hf g E z w h k
  constructor
  · intro hzero
    have hh := congrFun he 1
    simpa [hzero,Point.xRep_zero,specPair,smul_eq_mul] using hh.symm
  · intro hz
    have hh := congrFun he 1
    have h1 : (((k+1) • Point.some z w h).xRep 1)=0 := by
      have he' : t * (((k+1) • Point.some z w h).xRep 1)=0 := by
        simpa [specPair,smul_eq_mul,hz] using hh
      exact (mul_eq_zero.mp he').resolve_left ht
    generalize hm : (k+1) • Point.some z w h = P at *
    cases P with
    | zero => rfl
    | some x y hw => simp [Point.xRep_some] at h1

set_option pp.fullNames true
#print axioms specialized_kummer
#print axioms specialized_one
#print axioms specialized_two
#print axioms specialized_coordinate_all
#print axioms specialized_torsion_iff
end ATK.BSDEllipticSpecializedMultiplication
