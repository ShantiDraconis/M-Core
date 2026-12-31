import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Polynomial Finset MeasureTheory
open scoped BigOperators
namespace ATK.BurnolHilbertGeneral

/-- Index n+1 is the multiplicity m (positive). The nodes are explicit
positive and negative integers, and interpolation is over the reals. -/
def s (n : ℕ) := Finset.range (n+1)
def posNode (i : ℕ) : ℝ := i
def negNode (i : ℕ) : ℝ := -(i+1:ℕ)
noncomputable def interpPoly (n : ℕ) : ℝ[X] :=
  C ((n+1).factorial:ℝ) * Lagrange.basis (s n) posNode 0

noncomputable def coeff (n j : ℕ) : ℝ :=
  Lagrange.nodalWeight (s n) negNode j * (interpPoly n).eval (negNode j)

theorem posNode_inj : Function.Injective posNode := by
  intro i j h
  unfold posNode at h
  exact_mod_cast h

theorem negNode_inj : Function.Injective negNode := by
  intro i j h
  unfold negNode at h
  have h' : (i:ℝ) = j := by push_cast at h; linarith
  exact_mod_cast h'

theorem interp_degree (n : ℕ) : (interpPoly n).degree < (s n).card := by
  unfold interpPoly
  have h0 : 0 ∈ s n := by simp [s]
  rw [degree_mul, degree_C,zero_add,Lagrange.degree_basis posNode_inj.injOn h0]
  · simp [s]; norm_cast; omega
  · positivity

theorem interp_eval_pos (n i : ℕ) (hi : i ∈ s n) :
    (interpPoly n).eval (posNode i) = if i=0 then ((n+1).factorial:ℝ) else 0 := by
  unfold interpPoly
  rw [eval_mul,eval_C]
  by_cases h : i=0
  · subst i
    rw [Lagrange.eval_basis_self posNode_inj.injOn hi]
    simp
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) hi]
    simp [h]

private theorem product_succ_natcast (n : ℕ) :
    ∏ j ∈ range n, ((j:ℝ)+1) = (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]

private theorem prod_erase_zero {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ (range (n+1)).erase 0, f j = ∏ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : (range (n+1+1)).erase 0 = insert (n+1) ((range (n+1)).erase 0) := by
      ext j
      simp
      omega
    rw [hset,prod_insert (by simp),ih,prod_range_succ,mul_comm]

private theorem product_ratio (n : ℕ) :
    ∏ j ∈ range n, (((j:ℝ)+2)/((j:ℝ)+1)) = (n:ℝ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.cast_succ]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

/-- First barycentric coefficient computed in closed form. The complete
square m² comes from two factors m, neither imported as a premise. -/
theorem coeff_zero (n : ℕ) : coeff n 0 = ((n+1:ℕ):ℝ)^2 := by
  have hw : Lagrange.nodalWeight (s n) negNode 0 = (n.factorial:ℝ)⁻¹ := by
    unfold Lagrange.nodalWeight s
    rw [prod_erase_zero]
    simp only [negNode,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add]
    have heq (j : ℕ) : (-(1:ℝ) - -((j:ℝ)+1+1))⁻¹ = ((j:ℝ)+1)⁻¹ := by
      congr 1; ring
    rw [← product_succ_natcast,prod_inv_distrib]
    congr 1
    apply prod_congr rfl
    intro j hj
    ring_nf
  have hb : (Lagrange.basis (s n) posNode 0 : ℝ[X]).eval (-1) = (n:ℝ)+1 := by
    rw [Lagrange.basis,eval_prod]
    unfold s
    rw [prod_erase_zero]
    simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,posNode,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,zero_sub]
    have heq (j : ℕ) : (-((j:ℝ)+1))⁻¹ * (-1-((j:ℝ)+1)) =
        ((j:ℝ)+2)/((j:ℝ)+1) := by
      have hj : (j:ℝ)+1≠0 := by positivity
      field_simp
      ring
    simp_rw [heq, product_ratio]
  unfold coeff interpPoly
  rw [hw,eval_mul,eval_C,show negNode 0 = -1 by norm_num [negNode],hb,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hf : (n.factorial:ℝ)≠0 := by positivity
  field_simp

/-- The entire first inverse column is present: for every Hilbert row i,
the exact sum is delta_(i,0). This does not assume matrix invertibility. -/
theorem hilbert_column (n i : ℕ) (hi : i ∈ s n) :
    ∑ j ∈ s n, coeff n j / ((i:ℝ)+(j:ℝ)+1) = if i=0 then 1 else 0 := by
  have hp : interpPoly n =
      Lagrange.interpolate (s n) negNode (fun j => (interpPoly n).eval (negNode j)) :=
    Lagrange.eq_interpolate_of_eval_eq _ negNode_inj.injOn (interp_degree n) (fun _ _ => rfl)
  have hn (j : ℕ) (_ : j ∈ s n) : posNode i ≠ negNode j := by
    intro h
    unfold posNode negNode at h
    push_cast at h
    have h1 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    linarith
  have hb := Lagrange.eval_interpolate_not_at_node
    (r:=fun j => (interpPoly n).eval (negNode j)) hn
  rw [←hp] at hb
  have hsum : (∑ j ∈ s n,
      Lagrange.nodalWeight (s n) negNode j * (posNode i - negNode j)⁻¹ *
      (interpPoly n).eval (negNode j)) =
      ∑ j ∈ s n, coeff n j / ((i:ℝ)+(j:ℝ)+1) := by
    apply sum_congr rfl
    intro j hj
    unfold coeff posNode negNode
    push_cast
    ring
  rw [hsum,interp_eval_pos n i hi] at hb
  have hD : (Lagrange.nodal (s n) negNode).eval (posNode i) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node hn
  by_cases h : i=0
  · subst i
    have hD0 : (Lagrange.nodal (s n) negNode).eval (posNode 0) =
        ((n+1).factorial:ℝ) := by
      rw [Lagrange.eval_nodal]
      unfold s posNode negNode
      simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,sub_neg_eq_add,zero_add]
      exact product_succ_natcast _
    rw [hD0,if_pos rfl] at hb
    rw [if_pos rfl]
    have hF : ((n+1).factorial:ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hF)
    simpa using hb.symm
  · rw [if_neg h] at hb ⊢
    exact (mul_eq_zero.mp hb.symm).resolve_left hD

#print axioms coeff_zero
#print axioms hilbert_column

noncomputable def representerPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ s n, C (coeff n j) * X^j

noncomputable def representer (n : ℕ) (x : ℝ) : ℝ :=
  (representerPoly n).eval x

theorem representer_eval_sum (n : ℕ) (x : ℝ) :
    representer n x = ∑ j ∈ s n, coeff n j*x^j := by
  simp [representer,representerPoly,eval_finsetSum]

theorem representer_degree_le (n : ℕ) : (representerPoly n).natDegree ≤ n := by
  unfold representerPoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp [s] at hi; omega)

theorem representer_at_zero (n : ℕ) : representer n 0 = ((n+1:ℕ):ℝ)^2 := by
  rw [representer_eval_sum]
  have h0 : 0 ∈ s n := by simp [s]
  rw [← add_sum_erase _ _ h0]
  simp only [pow_zero,mul_one,coeff_zero]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro j hj
  have hj0 : j≠0 := (mem_erase.mp hj).1
  simp [zero_pow hj0]

/-- Exact duality with every monomial of degree less than the
multiplicity. The normalized cutoff Hilbert Gram is actually consumed. -/
theorem representer_monomial (n i : ℕ) (hi : i ∈ s n) :
    ∫ x in (0:ℝ)..1, representer n x*x^i = if i=0 then 1 else 0 := by
  simp_rw [representer_eval_sum,Finset.sum_mul,mul_assoc,←pow_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [←hilbert_column n i hi]
    apply sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,integral_pow]
    have hz : j+i+1≠0 := by omega
    simp [zero_pow hz,Nat.cast_add,add_comm j i,div_eq_mul_inv]
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

/-- Riesz representer of evaluation at zero in the exact polynomial space
of degree below m=n+1, using the unweighted L²[0,1] pairing. -/
theorem representer_evaluates (n : ℕ) (p : ℝ[X]) (hp : p.natDegree < n+1) :
    ∫ x in (0:ℝ)..1, representer n x*p.eval x = p.eval 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' hp]
  -- The RHS at zero is the constant coefficient; keep finite sum explicit.
  simp_rw [Finset.mul_sum]
  have hterm (j : ℕ) :
      ∫ x in (0:ℝ)..1, representer n x*(p.coeff j*x^j) =
      p.coeff j * ∫ x in (0:ℝ)..1, representer n x*x^j := by
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [hterm]
    apply sum_congr rfl
    intro j hj
    rw [representer_monomial n j (by exact hj)]
    by_cases h : j=0
    · subst j; simp
    · simp [h,zero_pow h]
  · intro j hj
    apply Continuous.intervalIntegrable
    unfold representer
    fun_prop

/-- The exact squared L² norm of the evaluation representer is m² for
every positive multiplicity m, not just a checked finite example. -/
theorem representer_norm_sq (n : ℕ) :
    ∫ x in (0:ℝ)..1, (representer n x)^2 = ((n+1:ℕ):ℝ)^2 := by
  have h := representer_evaluates n (representerPoly n)
    (Nat.lt_succ_of_le (representer_degree_le n))
  have h' : (∫ x in (0:ℝ)..1, representer n x*representer n x) = representer n 0 := h
  calc
    _ = ∫ x in (0:ℝ)..1, representer n x * representer n x := by simp only [pow_two]
    _ = _ := h'.trans (representer_at_zero n)

/-- Finite polynomial L² evaluation inequality, exact constant m². -/
theorem representer_reproducing_identity (n : ℕ) (p : ℝ[X]) (hp : p.natDegree < n+1) :
    (∫ x in (0:ℝ)..1, representer n x*p.eval x) = p.eval 0 ∧
      (∫ x in (0:ℝ)..1, (representer n x)^2) = ((n+1:ℕ):ℝ)^2 :=
  ⟨representer_evaluates n p hp, representer_norm_sq n⟩

#print axioms representer_eval_sum
#print axioms representer_degree_le
#print axioms representer_at_zero
#print axioms representer_monomial
#print axioms representer_evaluates
#print axioms representer_norm_sq
#print axioms representer_reproducing_identity

/-- Scale L is explicit; when L=log N, the finite cutoff norm² is
exactly m²/log N. This is the polynomial model, not yet a co-Poisson
test function in the actual Báez-Duarte complementary space. -/
noncomputable def cutoffRepresenter (n : ℕ) (L x : ℝ) : ℝ :=
  L⁻¹ * representer n (x/L)

theorem cutoff_representer_evaluates (n : ℕ) (L : ℝ) (hL : 0<L)
    (p : ℝ[X]) (hp : p.natDegree < n+1) :
    ∫ x in (0:ℝ)..L, cutoffRepresenter n L x*p.eval (x/L) = p.eval 0 := by
  unfold cutoffRepresenter
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (fun t => representer n t*p.eval t) hL.ne']
  simp only [zero_div,div_self hL.ne',smul_eq_mul]
  rw [←mul_assoc, inv_mul_cancel₀ hL.ne',one_mul]
  exact representer_evaluates n p hp

theorem cutoff_representer_norm_sq (n : ℕ) (L : ℝ) (hL : 0<L) :
    ∫ x in (0:ℝ)..L, (cutoffRepresenter n L x)^2 = ((n+1:ℕ):ℝ)^2/L := by
  unfold cutoffRepresenter
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (fun t => (representer n t)^2) hL.ne']
  simp only [zero_div,div_self hL.ne',smul_eq_mul]
  rw [representer_norm_sq]
  field_simp [hL.ne']

/-- Sharp evaluation inequality on the polynomial space, proved by the
nonnegative squared residual against the exact representer. -/
theorem evaluation_sq_le (n : ℕ) (p : ℝ[X]) (hp : p.natDegree < n+1) :
    (p.eval 0)^2 ≤ ((n+1:ℕ):ℝ)^2 * ∫ x in (0:ℝ)..1, (p.eval x)^2 := by
  let M : ℝ := ((n+1:ℕ):ℝ)^2
  let c : ℝ := p.eval 0 / M
  have hM : 0<M := by dsimp [M]; positivity
  have hn : 0 ≤ ∫ x in (0:ℝ)..1, (p.eval x-c*representer n x)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have heq : (fun x : ℝ => (p.eval x-c*representer n x)^2) =
      fun x => (p.eval x)^2 - 2*c*(representer n x*p.eval x) +
        c^2*(representer n x)^2 := by funext x; ring
  have h1 : IntervalIntegrable (fun x : ℝ => (p.eval x)^2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun x : ℝ => 2*c*(representer n x*p.eval x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold representer
    fun_prop
  have h3 : IntervalIntegrable (fun x : ℝ => c^2*(representer n x)^2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold representer
    fun_prop
  rw [heq,intervalIntegral.integral_add (h1.sub h2) h3,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul (2*c),intervalIntegral.integral_const_mul (c^2),
    representer_evaluates n p hp,representer_norm_sq] at hn
  change 0 ≤ (∫ x in (0:ℝ)..1, (p.eval x)^2)-2*c*p.eval 0+c^2*M at hn
  have hc : c*M=p.eval 0 := by dsimp [c]; field_simp [hM.ne']
  have hmul := mul_nonneg hM.le hn
  change (p.eval 0)^2 ≤ M * _
  nlinarith only [hmul,congrArg (fun y : ℝ => y*p.eval 0) hc,
    congrArg (fun y : ℝ => y*(c*M)) hc]

#print axioms cutoff_representer_evaluates
#print axioms cutoff_representer_norm_sq
#print axioms evaluation_sq_le
end ATK.BurnolHilbertGeneral
