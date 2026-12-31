import ATK.ParametricCore
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.LinearAlgebra.Vandermonde

/-! Symmetric invariant extraction, with original labels retained.
The power sums determine the root multiset only once actually supplied;
they do not determine an ordered tuple without further information. -/
namespace ATK.ParametricCore
namespace SymmetricInvariants
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

def p3 (x y z : K) := x+y+z
def q3 (x y z : K) := x*y+x*z+y*z
def r3 (x y z : K) := x*y*z
def S3 (x y z : K) (n : ℕ) := x^n+y^n+z^n

theorem second_power (x y z : K) :
    S3 x y z 2=p3 x y z^2-2*q3 x y z := by
  unfold S3 p3 q3; ring

theorem third_power (x y z : K) :
    S3 x y z 3=p3 x y z^3-3*p3 x y z*q3 x y z+3*r3 x y z := by
  unfold S3 p3 q3 r3; ring

theorem q_reconstruct (x y z : K) :
    q3 x y z=(p3 x y z^2-S3 x y z 2)/2 := by
  unfold S3 p3 q3; ring

theorem r_reconstruct (x y z : K) :
    r3 x y z=(p3 x y z^3-3*p3 x y z*S3 x y z 2+2*S3 x y z 3)/6 := by
  unfold S3 p3 r3; ring

theorem cubic_factored (x y z T : K) :
    (T-x)*(T-y)*(T-z)=T^3-p3 x y z*T^2+q3 x y z*T-r3 x y z := by
  unfold p3 q3 r3; ring

theorem cubic_roots_iff (x y z T : K) :
    T^3-p3 x y z*T^2+q3 x y z*T-r3 x y z=0 ↔ T=x ∨ T=y ∨ T=z := by
  rw [←cubic_factored,mul_eq_zero,mul_eq_zero]
  simp only [sub_eq_zero,or_assoc]

theorem cubic_from_moments (x y z T : K) :
    T^3-p3 x y z*T^2+(p3 x y z^2-S3 x y z 2)/2*T-
      (p3 x y z^3-3*p3 x y z*S3 x y z 2+2*S3 x y z 3)/6=0 ↔
      T=x ∨ T=y ∨ T=z := by
  rw [←q_reconstruct,←r_reconstruct,cubic_roots_iff]

theorem depressed_cubic (p q r W : K) :
    (W+p/3)^3-p*(W+p/3)^2+q*(W+p/3)-r =
    W^3+(q-p^2/3)*W+(-2*p^3/27+p*q/3-r) := by ring

/-- Cardano requires compatible branches, not arbitrary cube roots. -/
theorem cardano_branch (L M alpha beta : K)
    (hs : L^3+M^3= -beta) (hp : 3*L*M= -alpha) :
    (L+M)^3+alpha*(L+M)+beta=0 := by
  linear_combination hs+(L+M)*hp

def cardanoDelta (p q r : K) :=
  (-2*p^3/27+p*q/3-r)^2/4+(q-p^2/3)^3/27

theorem cubic_discriminant (x y z : K) :
    108*cardanoDelta (p3 x y z) (q3 x y z) (r3 x y z)=
      -((x-y)^2*(x-z)^2*(y-z)^2) := by
  unfold cardanoDelta p3 q3 r3; ring

theorem power_recurrence (x y z : K) (n : ℕ) :
    S3 x y z (n+3)=p3 x y z*S3 x y z (n+2)-
      q3 x y z*S3 x y z (n+1)+r3 x y z*S3 x y z n := by
  unfold S3 p3 q3 r3
  simp only [pow_add]
  ring

theorem power_four (x y z : K) :
    S3 x y z 4=p3 x y z^4-4*p3 x y z^2*q3 x y z+2*q3 x y z^2+4*p3 x y z*r3 x y z := by
  unfold S3 p3 q3 r3; ring

theorem power_five (x y z : K) :
    S3 x y z 5=p3 x y z^5-5*p3 x y z^3*q3 x y z+5*p3 x y z*q3 x y z^2+
      5*p3 x y z^2*r3 x y z-5*q3 x y z*r3 x y z := by
  unfold S3 p3 q3 r3; ring

theorem power_six (x y z : K) :
    S3 x y z 6=p3 x y z^6-6*p3 x y z^4*q3 x y z+9*p3 x y z^2*q3 x y z^2-2*q3 x y z^3+
      6*p3 x y z^3*r3 x y z-12*p3 x y z*q3 x y z*r3 x y z+3*r3 x y z^2 := by
  unfold S3 p3 q3 r3; ring

/-- The exact monic polynomial with every original labeled factor. -/
noncomputable def rootPolynomial {n : ℕ} (theta : Fin n → K) : Polynomial K :=
  ∏ i : Fin n, (X-C (theta i))

theorem rootPolynomial_eval {n : ℕ} (theta : Fin n → K) (t : K) :
    (rootPolynomial theta).eval t = ∏ i : Fin n, (t-theta i) := by
  simp [rootPolynomial,Polynomial.eval_prod]

theorem rootPolynomial_zero_iff {n : ℕ} (theta : Fin n → K) (t : K) :
    (rootPolynomial theta).eval t=0 ↔ ∃ i, t=theta i := by
  rw [rootPolynomial_eval,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem rootPolynomial_ne_zero {n : ℕ} (theta : Fin n → K) :
    rootPolynomial theta≠0 := by
  unfold rootPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact Polynomial.X_sub_C_ne_zero _

theorem rootPolynomial_degree {n : ℕ} (theta : Fin n → K) :
    (rootPolynomial theta).natDegree=n := by
  unfold rootPolynomial
  rw [Polynomial.natDegree_prod _ _ (fun i hi => Polynomial.X_sub_C_ne_zero _)]
  simp

theorem rootPolynomial_roots {n : ℕ} (theta : Fin n → K) :
    (rootPolynomial theta).roots = (Finset.univ : Finset (Fin n)).val.map theta := by
  unfold rootPolynomial
  rw [Polynomial.roots_prod _ _ (rootPolynomial_ne_zero theta)]
  simp [Polynomial.roots_X_sub_C,Multiset.bind_singleton]

noncomputable def powerSum {n : ℕ} (theta : Fin n → K) (k : ℕ) : K :=
  ∑ i : Fin n, theta i^k

noncomputable def elementary {n : ℕ} (theta : Fin n → K) (k : ℕ) : K :=
  MvPolynomial.eval theta (MvPolynomial.esymm (Fin n) K k)

theorem eval_psum_exact {n : ℕ} (theta : Fin n → K) (k : ℕ) :
    MvPolynomial.eval theta (MvPolynomial.psum (Fin n) K k)=powerSum theta k := by
  simp [MvPolynomial.psum,powerSum]

theorem elementary_zero {n : ℕ} (theta : Fin n → K) : elementary theta 0=1 := by
  simp [elementary,MvPolynomial.esymm_zero]

/-- Newton's identity evaluated at the actual, still unknown tuple. -/
theorem newton_identity {n : ℕ} (theta : Fin n → K) (k : ℕ) :
    (k:K)*elementary theta k =
      (-1)^(k+1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1<k),
          (-1)^a.1*elementary theta a.1*powerSum theta a.2 := by
  have h := congrArg (MvPolynomial.eval theta)
    (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,
    elementary,eval_psum_exact] using h

theorem newton_elementary_reconstruct {n : ℕ} (theta : Fin n → K) (k : ℕ) (hk : k≠0) :
    elementary theta k =
      ((-1)^(k+1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1<k),
          (-1)^a.1*elementary theta a.1*powerSum theta a.2)/(k:K) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hk)).mpr
  rw [mul_comm]
  exact newton_identity theta k

#print axioms eval_psum_exact
#print axioms elementary_zero
#print axioms newton_identity
#print axioms newton_elementary_reconstruct

/-- Preserve every pair difference, rather than only the discriminant. -/
def difference {n : ℕ} (theta : Fin n → K) (i j : Fin n) : K :=
  theta j-theta i

noncomputable def discriminant {n : ℕ} (theta : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j > i, (difference theta i j)^2

theorem discriminant_ne_zero_iff {n : ℕ} (theta : Fin n → K) :
    discriminant theta≠0 ↔ Function.Injective theta := by
  unfold discriminant
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,Finset.mem_Ioi,true_implies,
    difference]
  constructor
  · intro h i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hi|hj
    · exact h i j hi (by rw [he,sub_self,zero_pow (by decide)])
    · exact h j i hj (by rw [he,sub_self,zero_pow (by decide)])
  · intro h i j hij hj
    exact (pow_ne_zero 2 (sub_ne_zero.mpr (fun he => (ne_of_gt hij) (h he)))) hj

noncomputable def powerJacobian {n : ℕ} (theta : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i : Fin n => ((i.val+1:ℕ):K)) * (Matrix.vandermonde theta).transpose

theorem powerJacobian_det {n : ℕ} (theta : Fin n → K) :
    (powerJacobian theta).det =
      (∏ i : Fin n, ((i.val+1:ℕ):K)) * ∏ i : Fin n, ∏ j > i, difference theta i j := by
  rw [powerJacobian,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose,Matrix.det_vandermonde]
  rfl

theorem jacobian_row_factor {n : ℕ} :
    (∏ i : Fin n, ((i.val+1:ℕ):K))=(n.factorial:K) := by
  rw [show (∏ i : Fin n, ((i.val+1:ℕ):K))=(∏ i ∈ Finset.range n, ((i+1:ℕ):K)) from
    Fin.prod_univ_eq_prod_range (fun i => ((i+1:ℕ):K)) n]
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]

theorem jacobian_factorial_exact {n : ℕ} (theta : Fin n → K) :
    (powerJacobian theta).det=(n.factorial:K)*∏ i : Fin n, ∏ j > i,difference theta i j := by
  rw [powerJacobian_det,jacobian_row_factor]

#print axioms jacobian_row_factor
#print axioms jacobian_factorial_exact

theorem powerJacobian_det_square {n : ℕ} (theta : Fin n → K) :
    (powerJacobian theta).det^2=(∏ i : Fin n, ((i.val+1:ℕ):K))^2*discriminant theta := by
  rw [powerJacobian_det,mul_pow]
  congr 1
  unfold discriminant
  simp only [Finset.prod_pow]

theorem powerJacobian_ne_zero_iff {n : ℕ} (theta : Fin n → K) :
    (powerJacobian theta).det≠0 ↔ Function.Injective theta := by
  have hp : (∏ i : Fin n, ((i.val+1:ℕ):K))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact_mod_cast Nat.succ_ne_zero i.val
  have h := powerJacobian_det_square theta
  constructor
  · intro hn
    apply (discriminant_ne_zero_iff theta).mp
    intro hz
    rw [hz,mul_zero] at h
    exact (pow_ne_zero 2 hn) h
  · intro hi hz
    rw [hz,zero_pow (by decide)] at h
    exact (mul_ne_zero (pow_ne_zero _ hp) ((discriminant_ne_zero_iff theta).mpr hi)) h.symm

theorem pairs186_count : Nat.choose 186 2=17205 := by norm_num [Nat.choose_two_right]
theorem matrix186_count : 186*186=34596 := by decide
theorem symmetric186_count : 186+Nat.choose 186 2=17391 := by rw [pairs186_count]

/-- Arbitrary positive-definite coupling matrices do NOT force any prescribed
real eigenvalue. This directly refutes that inference, not a terminal conjecture. -/
theorem fixed_eigenvalue_not_forced (c : ℝ) :
    ∃ M : Matrix (Fin 38) (Fin 38) ℝ, M.PosDef ∧
      ¬ ∃ v : Fin 38 → ℝ, v≠0 ∧ M.mulVec v=c • v := by
  refine ⟨Matrix.diagonal (fun _ => |c|+1),Matrix.PosDef.diagonal (fun _ => by positivity),?_⟩
  rintro ⟨v,hv,he⟩
  apply hv
  funext i
  have hi := congrFun he i
  rw [Matrix.mulVec_diagonal] at hi
  change (|c|+1)*v i=c*v i at hi
  have hp : |c|+1-c≠0 := by linarith [le_abs_self c]
  have hz : (|c|+1-c)*v i=0 := by linarith [hi]
  exact (mul_eq_zero.mp hz).resolve_left hp

#print axioms second_power
#print axioms third_power
#print axioms q_reconstruct
#print axioms r_reconstruct
#print axioms cubic_factored
#print axioms cubic_roots_iff
#print axioms cubic_from_moments
#print axioms depressed_cubic
#print axioms cardano_branch
#print axioms cubic_discriminant
#print axioms power_recurrence
#print axioms power_four
#print axioms power_five
#print axioms power_six
#print axioms rootPolynomial_eval
#print axioms rootPolynomial_zero_iff
#print axioms rootPolynomial_ne_zero
#print axioms rootPolynomial_degree
#print axioms rootPolynomial_roots
#print axioms discriminant_ne_zero_iff
#print axioms powerJacobian_det
#print axioms powerJacobian_det_square
#print axioms powerJacobian_ne_zero_iff
#print axioms pairs186_count
#print axioms matrix186_count
#print axioms symmetric186_count
#print axioms fixed_eigenvalue_not_forced
end SymmetricInvariants
end ATK.ParametricCore
