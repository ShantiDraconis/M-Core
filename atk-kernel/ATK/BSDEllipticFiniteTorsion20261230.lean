import ATK.BSDEllipticThreeDivisible20261230
open Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.BSDEllipticFiniteTorsion
open ATK.BSDEllipticTwoDivisible ATK.BSDEllipticThreeDivisible
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem finite_kernel_of_x_coordinate (E : WeierstrassCurve K) (n : ℕ) (hn : n≠0)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      (E.ΨSq (n:ℤ)).eval z≠0 →
      (n • Point.some z w h).xRep =
        ![(E.Φ (n:ℤ)).eval z/(E.ΨSq (n:ℤ)).eval z,1]) :
    Finite {P : E.toAffine.Point // n • P = 0} := by
  classical
  have hp : E.ΨSq (n:ℤ) ≠ 0 := E.ΨSq_ne_zero (by exact_mod_cast hn)
  have hf : {P : E.toAffine.Point | n • P = 0}.Finite := by
    apply Set.Finite.of_finite_fibers (fun P : E.toAffine.Point => P.xRep 0)
    · apply ((Set.finite_singleton (1:K)).union (Polynomial.finite_setOfPred_isRoot hp)).subset
      rintro _ ⟨P,hP,rfl⟩
      cases P with
      | zero => exact Or.inl (by simp [Point.xRep])
      | some x y h =>
        apply Or.inr
        change (E.ΨSq (n:ℤ)).eval ((Point.some x y h).xRep 0)=0
        rw [Point.xRep_some,Matrix.cons_val_zero]
        by_contra hd
        have hh := hcoord x y h hd
        change n • Point.some x y h = 0 at hP
        rw [hP,Point.xRep_zero] at hh
        have hcontra := congrArg (fun v : Fin 2 → K => v 1) hh
        simp at hcontra
    · intro x hx
      exact (WeierstrassCurve.Affine.finite_preimage_xRep0 (W:=E.toAffine) x).subset (fun P hp => hp.2)
  exact hf

theorem double_coordinate (E : WeierstrassCurve K) (x y : K)
    (h : E.toAffine.Nonsingular x y) (hsq : (E.ΨSq 2).eval x ≠ 0) :
    ((2:ℕ) • Point.some x y h).xRep = ![(E.Φ 2).eval x/(E.ΨSq 2).eval x,1] := by
  classical
  have hd : doubleDen E x≠0 := by simpa only [E.ΨSq_two,eval_den] using hsq
  have hyne : y≠E.toAffine.negY x y := by
    intro he
    apply hd
    rw [WeierstrassCurve.Affine.negY] at he
    have hv : 2*y+E.a₁*x+E.a₃=0 := by linear_combination he
    rw [←doubleDen_eq_square h.1,hv]
    norm_num
  rw [two_nsmul,Point.xRep_add_self_of_Y_ne h hyne]
  simp only [E.Φ_two,E.ΨSq_two,eval_den,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,doubleNum]
  rfl

theorem finite_two_torsion (E : WeierstrassCurve K) :
    Finite {P : E.toAffine.Point // (2:ℕ) • P=0} :=
  finite_kernel_of_x_coordinate E 2 (by decide) (double_coordinate E)

theorem finite_three_torsion (E : WeierstrassCurve K) [E.IsElliptic] :
    Finite {P : E.toAffine.Point // (3:ℕ) • P=0} :=
  finite_kernel_of_x_coordinate E 3 (by decide) (triple_coordinate E)

theorem finite_mul_torsion {G : Type*} [AddCommGroup G] (m n : ℕ)
    (hm : Finite {x : G // m • x = 0})
    (hn : Finite {x : G // n • x = 0})
    (div : ∀ x : G, ∃ y : G, n • y = x) :
    Finite {x : G // (m*n) • x = 0} := by
  classical
  let T := {x : G // m • x = 0}
  let U := {x : G // n • x = 0}
  let V := {x : G // (m*n) • x = 0}
  letI : Finite T := hm
  letI : Finite U := hn
  let half (a : T) : G := Classical.choose (div a.val)
  have hh (a : T) : n • half a = a.val := Classical.choose_spec (div a.val)
  let r (x : V) : T := ⟨n • x.val,by rw [←mul_smul]; exact x.property⟩
  let f : V → T × U := fun x =>
    (r x,⟨x.val-half (r x),by
      rw [nsmul_sub,hh]
      change n • x.val - n • x.val = 0
      exact sub_self _⟩)
  apply Finite.of_injective f
  intro x y he
  have h1 : r x = r y := congrArg Prod.fst he
  have h2 := congrArg (fun p : T × U => p.2.val) he
  change x.val-half (r x)=y.val-half (r y) at h2
  rw [h1] at h2
  exact Subtype.ext (by simpa using congrArg (fun a => a+half (r y)) h2)

theorem finite_pow_torsion {G : Type*} [AddCommGroup G] (n : ℕ)
    (hn : Finite {x : G // n • x = 0})
    (div : ∀ x : G, ∃ y : G, n • y = x) (k : ℕ) :
    Finite {x : G // (n^k) • x = 0} := by
  induction k with
  | zero =>
    let T := {x : G // (n^(0:ℕ)) • x = 0}
    have hz (a : T) : a.val=0 := by simpa using a.property
    letI : Subsingleton T := ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩
    exact Finite.of_subsingleton
  | succ k ih => simpa only [pow_succ] using finite_mul_torsion (n^k) n ih hn div

theorem finite_two_three_pow_torsion (E : WeierstrassCurve K) [E.IsElliptic]
    (a b : ℕ) : Finite {P : E.toAffine.Point // (2^a*3^b : ℕ) • P=0} :=
  finite_mul_torsion (2^a) (3^b)
    (finite_pow_torsion 2 (finite_two_torsion E) (two_divisible E) a)
    (finite_pow_torsion 3 (finite_three_torsion E) (three_divisible E) b)
    (three_pow_divisible E b)
#print axioms finite_kernel_of_x_coordinate
#print axioms finite_two_torsion
#print axioms finite_three_torsion
#print axioms finite_mul_torsion
#print axioms finite_pow_torsion
#print axioms finite_two_three_pow_torsion
end ATK.BSDEllipticFiniteTorsion

