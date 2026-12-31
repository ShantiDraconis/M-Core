import ATK.FiniteTorsionLayers
import ATK.BSDEllipticTwoDivisible20261230
import Mathlib.Data.Fintype.Option

/-! Cardinality of actual elliptic 2-power torsion and fibers. The algebraic
root-count step uses the nonsingular cubic 2-torsion polynomial, not an assumed
finite-dimensionality of the points. The multiplicative step consumes only
the already-proved surjectivity of duplication. -/
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticTwoTorsionCardinality
open ATK.FiniteTorsionLayers

section Generic
variable (G : Type*) [AddCommGroup G]

/-- Multiplication by two, from the (k+1)-th to the k-th layer. -/
def doubleMap (k : ℕ) : layer G (2^(k+1)) →+ layer G (2^k) where
  toFun x := ⟨2 • x.val, by
    change (2^k : ℕ) • (2 • x.val) = 0
    rw [← mul_nsmul,← pow_succ']
    exact x.property⟩
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem doubleMap_surjective (hdiv : ∀ x : G, ∃ y : G, 2 • y = x) (k : ℕ) :
    Function.Surjective (doubleMap G k) := by
  intro x
  obtain ⟨y,hy⟩ := hdiv x.val
  refine ⟨⟨y, ?_⟩,Subtype.ext hy⟩
  change (2^(k+1) : ℕ) • y = 0
  rw [pow_succ',mul_nsmul,hy]
  exact x.property

/-- The actual kernel of this map is G[2]. -/
def doubleKernelEquiv (k : ℕ) : (doubleMap G k).ker ≃ layer G 2 where
  toFun x := ⟨x.val.val, congrArg (fun z : layer G (2^k) => z.val) x.property⟩
  invFun x := ⟨⟨x.val, by
    change (2^(k+1) : ℕ) • x.val = 0
    rw [pow_succ',mul_nsmul,show (2:ℕ) • x.val = 0 from x.property,nsmul_zero]⟩,
    Subtype.ext x.property⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

theorem cardinal_step (hdiv : ∀ x : G, ∃ y : G, 2 • y = x) (k : ℕ) :
    Nat.card (layer G (2^(k+1))) =
      Nat.card (layer G 2) * Nat.card (layer G (2^k)) := by
  have hc := AddSubgroup.card_ker_mul_card_of_surjective (doubleMap_surjective G hdiv k)
  rw [Nat.card_congr (doubleKernelEquiv G k)] at hc
  exact hc.symm

theorem finite_two_pow_layers (hf : Finite (layer G 2)) (k : ℕ) :
    Finite (layer G (2^k)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    letI : Subsingleton (layer G 1) := ⟨fun a b => by
      apply Subtype.ext
      have ha : 1 • a.val = 0 := a.property
      have hb : 1 • b.val = 0 := b.property
      simpa only [one_nsmul] using ha.trans hb.symm⟩
    infer_instance
  | succ k ih =>
    rw [pow_succ]
    exact finite_layer_mul G _ _ ih hf

theorem cardinal_two_pow_layers (hdiv : ∀ x : G, ∃ y : G, 2 • y = x) (k : ℕ) :
    Nat.card (layer G (2^k)) = Nat.card (layer G 2)^k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    letI : Unique (layer G 1) :=
      { default := 0
        uniq := fun x => by
          apply Subtype.ext
          change x.val = (0 : G)
          have hx : 1 • x.val = 0 := x.property
          simpa only [one_nsmul] using hx }
    simp
  | succ k ih =>
    rw [cardinal_step G hdiv k, ih,pow_succ']

/-- Translation by a chosen solution, in every group and at every n. -/
def fiberEquivLayer (n : ℕ) (P Q : G) (hQ : n • Q = P) :
    {R : G // n • R = P} ≃ layer G n where
  toFun r := ⟨r.val-Q, by
    change n • (r.val-Q) = 0
    rw [nsmul_sub,r.property,hQ,sub_self]⟩
  invFun t := ⟨t.val+Q, by rw [nsmul_add,show n • t.val = 0 from t.property,hQ,zero_add]⟩
  left_inv r := by apply Subtype.ext; simp
  right_inv t := by apply Subtype.ext; simp

end Generic
section Elliptic
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

noncomputable def roots2 : Finset K := E.twoTorsionPolynomial.roots.toFinset

theorem poly_two_nonzero : E.twoTorsionPolynomial.toPoly ≠ 0 :=
  Cubic.ne_zero_of_a_ne_zero (show E.twoTorsionPolynomial.a ≠ 0 from by
    change (4:K) ≠ 0
    norm_num)

theorem mem_roots2 {x : K} :
    x ∈ roots2 E ↔ E.twoTorsionPolynomial.toPoly.IsRoot x := by
  simp only [roots2,Cubic.roots,Multiset.mem_toFinset,Polynomial.mem_roots (poly_two_nonzero E)]

theorem roots2_card : (roots2 E).card = 3 := by
  let P := E.twoTorsionPolynomial
  have ha : P.a ≠ 0 := by change (4 : K) ≠ 0; norm_num
  have hd : P.discr ≠ 0 := E.twoTorsionPolynomial_discr_ne_zero_of_isElliptic
    (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0))
  have hs : (P.toPoly.map (RingHom.id K)).Splits := by
    rw [Polynomial.map_id]
    exact IsAlgClosed.splits _
  have hc := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id K) ha hs hd
  have hm : Cubic.map (RingHom.id K) P = P := by cases P; rfl
  rw [hm] at hc
  exact hc

/-- Every finite root produces an affine point, uniqueness on the 2-layer
being encoded by xRep's sign involution. -/
noncomputable def toRootOption (P : E.toAffine.Point) (hP : 2 • P = 0) :
    Option (roots2 E) :=
  match P with
  | .zero => none
  | .some x y h => some ⟨x,(mem_roots2 E).mpr
      (Point.isRoot_twoTorsionPolynomial_of_add_self h (by simpa only [two_nsmul] using hP))⟩

private theorem neg_eq_of_two_torsion {P : E.toAffine.Point} (h : 2 • P = 0) : -P = P := by
  have hz : P+P=0 := by simpa only [two_nsmul] using h
  calc
    -P = -P + 0 := (add_zero _).symm
    _ = -P + (P+P) := by rw [hz]
    _ = P := by abel

theorem rootOption_injective :
    Function.Injective (fun P : layer E.toAffine.Point 2 => toRootOption E P.val P.property) := by
  intro P Q hPQ
  obtain ⟨P,hP⟩ := P
  obtain ⟨Q,hQ⟩ := Q
  apply Subtype.ext
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => simp [toRootOption] at hPQ
  | some x y h =>
    cases Q with
    | zero => simp [toRootOption] at hPQ
    | some x' y' h' =>
      have hx : x = x' := congrArg Subtype.val (Option.some.inj hPQ)
      have hr : (Point.some x y h).xRep = (Point.some x' y' h').xRep := by
        rw [Point.xRep_some,Point.xRep_some,hx]
      rcases Point.xRep_eq_xRep_iff.mp hr with he|he
      · exact he
      · exact he.trans (neg_eq_of_two_torsion E hQ)

theorem rootOption_surjective :
    Function.Surjective (fun P : layer E.toAffine.Point 2 => toRootOption E P.val P.property) := by
  intro r
  cases r with
  | none => exact ⟨0,rfl⟩
  | some x =>
    have hx := (mem_roots2 E).mp x.property
    obtain ⟨y,hn,he⟩ := (Point.isRoot_twoTorsionPolynomial_iff
      ⟨by norm_num⟩ E.isUnit_Δ.ne_zero x.val).mp hx
    refine ⟨⟨Point.some x.val y hn,?h⟩,?_⟩
    · change (2:ℕ) • Point.some x.val y hn = 0
      simpa only [two_nsmul] using he
    · simp only [toRootOption]

noncomputable def twoTorsionEquivRoots :
    layer E.toAffine.Point 2 ≃ Option (roots2 E) :=
  Equiv.ofBijective _ ⟨rootOption_injective E,rootOption_surjective E⟩

theorem finite_twoTorsion : Finite (layer E.toAffine.Point 2) :=
  Finite.of_injective (twoTorsionEquivRoots E) (twoTorsionEquivRoots E).injective

theorem card_twoTorsion : Nat.card (layer E.toAffine.Point 2) = 4 := by
  rw [Nat.card_congr (twoTorsionEquivRoots E),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_coe,roots2_card]

theorem finite_twoPowerTorsion (k : ℕ) :
    Finite (layer E.toAffine.Point (2^k)) :=
  finite_two_pow_layers E.toAffine.Point (finite_twoTorsion E) k

theorem card_twoPowerTorsion (k : ℕ) :
    Nat.card (layer E.toAffine.Point (2^k)) = 4^k := by
  rw [cardinal_two_pow_layers E.toAffine.Point
    (ATK.BSDEllipticTwoDivisible.two_divisible E) k,card_twoTorsion E]

theorem card_twoPowerFiber (k : ℕ) (P : E.toAffine.Point) :
    Finite {Q : E.toAffine.Point // (2^k : ℕ) • Q = P} ∧
    Nat.card {Q : E.toAffine.Point // (2^k : ℕ) • Q = P} = 4^k := by
  obtain ⟨Q,hQ⟩ := ATK.BSDEllipticTwoDivisible.two_pow_divisible E k P
  let e := fiberEquivLayer E.toAffine.Point (2^k) P Q hQ
  letI : Finite (layer E.toAffine.Point (2^k)) := finite_twoPowerTorsion E k
  exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e).trans (card_twoPowerTorsion E k)⟩

end Elliptic

set_option pp.fullNames true
#print axioms doubleMap_surjective
#print axioms doubleKernelEquiv
#print axioms cardinal_step
#print axioms finite_two_pow_layers
#print axioms cardinal_two_pow_layers
#print axioms fiberEquivLayer
#print axioms poly_two_nonzero
#print axioms mem_roots2
#print axioms roots2_card
#print axioms rootOption_injective
#print axioms rootOption_surjective
#print axioms twoTorsionEquivRoots
#print axioms finite_twoTorsion
#print axioms card_twoTorsion
#print axioms finite_twoPowerTorsion
#print axioms card_twoPowerTorsion
#print axioms card_twoPowerFiber
end ATK.BSDEllipticTwoTorsionCardinality
