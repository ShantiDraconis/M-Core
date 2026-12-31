import ATK.BSDEllipticPrimeToResidueTorsion20261230
open Field Classical Polynomial WeierstrassCurve
namespace ATK.BSDEllipticKummerGoodReduction
open ATK.BSDEllipticIntegralCoordinates
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {R : Type*} [CommRing R]

theorem map_kumD (f : R →+* K) (p q : R[X]) :
    (kumD p q).map f=kumD (p.map f) (q.map f) := by simp [kumD]

/-- The three exact homogeneous Kummer identities hold in the integral
coefficient ring itself; injectivity transports proof, not a new axiom. -/
theorem integral_kummer (f : R →+* K) (hf : Function.Injective f)
    (E : WeierstrassCurve R) [(E.map f).IsElliptic] (k : ℕ) :
    let a := integralPair E k
    let b := integralPair E (k+1)
    let c := integralPair E (k+2)
    kumT E b.1 b.2=a.1*c.1 ∧ kumS E b.1 b.2=a.1*c.2+a.2*c.1 ∧ kumD b.1 b.2=a.2*c.2 := by
  dsimp only
  have ha := integralPair_map f hf E k
  have hb := integralPair_map f hf E (k+1)
  have hc := integralPair_map f hf E (k+2)
  have h := normalized_kummer (E.map f) k
  have hi := Polynomial.map_injective f hf
  refine ⟨hi ?_,hi ?_,hi ?_⟩
  · rw [map_kumT,Polynomial.map_mul,ha.1,hb.1,hb.2,hc.1]
    exact h.1
  · rw [map_kumS,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
    exact h.2.1
  · rw [map_kumD,Polynomial.map_mul,ha.2,hb.1,hb.2,hc.2]
    exact h.2.2

section Residue
variable {L : Type*} [Field L]

/-- Native Kummer discriminant identity excludes simultaneous zeros whenever
the middle pair is nonzero, in every characteristic. -/
theorem kummer_eval_nonzero (W : WeierstrassCurve L) [W.IsElliptic]
    (p q : L[X]) (z : L) (hpq : p.eval z≠0 ∨ q.eval z≠0) :
    (kumT W p q).eval z≠0 ∨ (kumS W p q).eval z≠0 ∨ (kumD p q).eval z≠0 := by
  let v : Fin 3 → L := ![z*p.eval z,z*q.eval z+p.eval z,q.eval z]
  have hv : v≠0 := by
    intro he
    have hq := congrFun he 2
    have hp := congrFun he 1
    simp [v] at hq
    simp [v,hq] at hp
    rcases hpq with hn|hn
    · exact hn hp
    · exact hn hq
  by_contra! h
  apply W.addSubMap_ne_zero hv
  ext i
  fin_cases i
  · simp [WeierstrassCurve.addSubMap,v,kumT] at h ⊢
    linear_combination h.1
  · simp [WeierstrassCurve.addSubMap,v,kumS] at h ⊢
    linear_combination h.2.1
  · have hD := h.2.2
    simp [WeierstrassCurve.addSubMap,v,kumD] at hD ⊢
    linear_combination (z*q.eval z-p.eval z)*hD

theorem kumT_map_any (f : R →+* L) (E : WeierstrassCurve R) (p q : R[X]) :
    (kumT E p q).map f=kumT (E.map f) (p.map f) (q.map f) := by
  simp [kumT,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈]
theorem kumS_map_any (f : R →+* L) (E : WeierstrassCurve R) (p q : R[X]) :
    (kumS E p q).map f=kumS (E.map f) (p.map f) (q.map f) := by
  simp [kumS,WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆]
theorem kumD_map_any (f : R →+* L) (p q : R[X]) :
    (kumD p q).map f=kumD (p.map f) (q.map f) := by simp [kumD]

/-- The duplication pair has no joint root, even in characteristic two.
Use the discriminant noncollision theorem, so no division by 2 or 3 occurs. -/
theorem two_pair_nonzero (W : WeierstrassCurve L) [W.IsElliptic] (z : L) :
    (W.Φ 2).eval z≠0 ∨ (W.ΨSq 2).eval z≠0 := by
  have hn : ((1: L[X]).eval z)≠0 := by simp
  have h := kummer_eval_nonzero W X 1 z (Or.inr hn)
  have hT : kumT W X 1=W.Φ 2 := by
    simp [kumT,W.Φ_two,map_ofNat]
    ring
  have hS : kumS W X 1=W.ΨSq 2 := by
    simp [kumS,W.ΨSq_two,WeierstrassCurve.Ψ₂Sq,map_ofNat]
    ring
  have hD : kumD (X:L[X]) 1=0 := by simp [kumD]
  rw [hT,hS,hD,eval_zero] at h
  simpa using h

/-- For every multiplier, specialization at a good reduction has no common
affine zero of the integral numerator/denominator pair. Independently holds
when the multiplier equals the residue characteristic. -/
theorem reduced_pair_nonzero (f : R →+* K) (hf : Function.Injective f)
    (g : R →+* L) (E : WeierstrassCurve R) [(E.map f).IsElliptic] [(E.map g).IsElliptic]
    (z : L) : ∀ k : ℕ,
      ((integralPair E k).1.map g).eval z≠0 ∨ ((integralPair E k).2.map g).eval z≠0
  | 0 => by simp [integralPair]
  | 1 => by
    simp only [integralPair,←WeierstrassCurve.map_Φ,←WeierstrassCurve.map_ΨSq]
    exact two_pair_nonzero (E.map g) z
  | k+2 => by
    let a := integralPair E k
    let b := integralPair E (k+1)
    let c := integralPair E (k+2)
    have hb := reduced_pair_nonzero f hf g E z (k+1)
    have h := integral_kummer f hf E k
    change kumT E b.1 b.2=a.1*c.1 ∧ kumS E b.1 b.2=a.1*c.2+a.2*c.1 ∧ kumD b.1 b.2=a.2*c.2 at h
    have hT := congrArg (Polynomial.map g) h.1
    have hS := congrArg (Polynomial.map g) h.2.1
    have hD := congrArg (Polynomial.map g) h.2.2
    rw [kumT_map_any,Polynomial.map_mul] at hT
    rw [kumS_map_any,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at hS
    rw [kumD_map_any,Polynomial.map_mul] at hD
    change (c.1.map g).eval z≠0 ∨ (c.2.map g).eval z≠0
    by_contra! hc
    have hT0 := congrArg (Polynomial.eval z) hT
    have hS0 := congrArg (Polynomial.eval z) hS
    have hD0 := congrArg (Polynomial.eval z) hD
    simp only [eval_mul,eval_add,hc.1,hc.2,mul_zero,add_zero] at hT0 hS0 hD0
    exact (kummer_eval_nonzero (E.map g) (b.1.map g) (b.2.map g) z hb).elim
      (fun h => h hT0) (fun h => h.elim (fun h => h hS0) (fun h => h hD0))

/-- The specialized numerator retains its full degree n², while the
denominator has degree at most n²−1; the missing top coefficient is the
homogeneous projective infinity coordinate. -/
theorem good_reduction_degrees (f : R →+* K) (hf : Function.Injective f)
    (g : R →+* L) (E : WeierstrassCurve R) [(E.map f).IsElliptic] (k : ℕ) :
    ((integralPair E k).1.map g).Monic ∧
    ((integralPair E k).1.map g).natDegree=(k+1)^2 ∧
    ((integralPair E k).2.map g).natDegree+1≤(k+1)^2 := by
  have hm := integralPair_monic f hf E k
  have hp := (integralPair_map f hf E k).1
  have hq := (integralPair_map f hf E k).2
  have hpd := congrArg natDegree hp
  have hqd := congrArg natDegree hq
  rw [natDegree_map_eq_of_injective hf,normP_deg] at hpd
  rw [natDegree_map_eq_of_injective hf] at hqd
  refine ⟨hm.map g,by rw [hm.natDegree_map,hpd],?_⟩
  have hdeg := normQ_deg (E.map f) k
  have hle := natDegree_map_le (p:=(integralPair E k).2) (f:=g)
  omega

end Residue
set_option pp.fullNames true
#print axioms integral_kummer
#print axioms kummer_eval_nonzero
#print axioms two_pair_nonzero
#print axioms reduced_pair_nonzero
#print axioms good_reduction_degrees
end ATK.BSDEllipticKummerGoodReduction
