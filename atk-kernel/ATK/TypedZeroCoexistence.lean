import ATK.OrientedZero
import ATK.BaezDuarteBridge
import Mathlib.Tactic

namespace ATK.TypedZeroCoexistence

/-- Labels classify mathematical assertions, not new scalar identities. -/
inductive ZeroKind
  | scalar | integer | rational | complex | vector | matrix | tensor
  | fromPositive | fromNegative | algebraicAsymptotic | exponentialAsymptotic
  | logarithmicAsymptotic | oscillatory | cancellation | differential | integral
  | spectral | norm | projection | modular | distribution | almostEverywhere
  | cohomology | logical | probabilistic | measure | multiplicity | residual
  | variational | orthogonal | equivalence | identicallyZero
  deriving DecidableEq, Repr

universe u v w
structure OperatorFamily (D : Type u) (I : Type v) where
  Codomain : I → Type w
  zero : ∀ i, Zero (Codomain i)
  apply : ∀ i, D → Codomain i
  kind : I → ZeroKind

def annuls {D : Type u} {I : Type v} (F : OperatorFamily D I) (x : D) (i : I) : Prop :=
  F.apply i x = @Zero.zero _ (F.zero i)

def zeroIndices {D : Type u} {I : Type v} (F : OperatorFamily D I) (x : D) : Set I :=
  {i | annuls F x i}

def nonzeroIndices {D : Type u} {I : Type v} (F : OperatorFamily D I) (x : D) : Set I :=
  {i | ¬ annuls F x i}

theorem signature_partition {D : Type u} {I : Type v} (F : OperatorFamily D I) (x : D) :
    zeroIndices F x ∪ nonzeroIndices F x = Set.univ ∧
    zeroIndices F x ∩ nonzeroIndices F x = ∅ := by
  classical
  constructor <;> ext i <;> simp [zeroIndices, nonzeroIndices, Classical.em]

theorem signature_same_index_impossible {D : Type u} {I : Type v}
    (F : OperatorFamily D I) (x : D) (i : I) :
    ¬ (annuls F x i ∧ ¬ annuls F x i) := fun h => h.2 h.1

theorem signature_count (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by
  simp

def sampleVector : Fin 4 → ℝ := ![1,-1,2,-2]

theorem coexistence_example :
    (∑ i, sampleVector i) = 0 ∧
    (∑ i, (sampleVector i)^2) = 10 ∧
    (∏ i, sampleVector i) = 4 ∧ sampleVector ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [sampleVector, Fin.sum_univ_succ]
  · norm_num [sampleVector, Fin.sum_univ_succ]
  · norm_num [sampleVector, Fin.prod_univ_succ]
  · intro h
    have hh := congrFun h (0 : Fin 4)
    norm_num [sampleVector] at hh

theorem complex_components (z : ℂ) :
    z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · rintro rfl
    simp
  · intro h
    apply Complex.ext <;> simp [h.1,h.2]

theorem norm_projection (z : ℂ) :
    ‖z‖ ^ 2 = 0 ↔ z = 0 := by simp

theorem exact_annulment {R : Type*} [AddGroup R] (a b : R) :
    a - b = 0 ↔ a = b := sub_eq_zero

theorem discrete_annulment (r : ℤ) (h : |r| < 1) : r = 0 := by
  rw [abs_lt] at h
  omega

theorem beal_residual (a b c p q r : ℕ) :
    ((a : ℤ)^p + (b : ℤ)^q - (c : ℤ)^r = 0) ↔ a^p+b^q=c^r := by
  rw [sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem beal_nonprimitive_example :
    (4:ℤ)^4+2^8-8^3=0 ∧ Nat.gcd (Nat.gcd 4 2) 8=2 := by decide

theorem functional_annulment {D V : Type*} [Zero V] (f : D → V) :
    f = 0 ↔ ∀ x, f x = 0 := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    funext x
    exact h x

def boolError (u v : Bool) : ℕ := if u = v then 0 else 1

theorem boolError_zero (u v : Bool) : boolError u v = 0 ↔ u = v := by
  by_cases h : u = v <;> simp [boolError,h]

theorem universal_correctness {D : Type*} (M L : D → Bool) :
    (∀ x, boolError (M x) (L x) = 0) ↔ ∀ x, M x = L x := by
  simp only [boolError_zero]

theorem rank_defect (a r : ℕ) : (a:ℤ) - (r:ℤ) = 0 ↔ a=r := by omega

theorem rank_sha_defect (a r : ℕ) (sha : ℝ) (h : 0 ≤ sha) :
    |(a:ℝ)-(r:ℝ)|+sha=0 ↔ a=r ∧ sha=0 := by
  constructor
  · intro hz
    have h1 : |(a:ℝ)-(r:ℝ)| = 0 := by linarith [abs_nonneg ((a:ℝ)-(r:ℝ))]
    have h2 : (a:ℝ)=(r:ℝ) := sub_eq_zero.mp (abs_eq_zero.mp h1)
    exact ⟨by exact_mod_cast h2, by linarith⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem signed_cancellation_counterexample :
    |(1:ℝ)-0|+(-1)=0 ∧ (1:ℕ) ≠ 0 := by norm_num

theorem cohomology_residual {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n : ℕ} (α : V) (q : Fin n → ℚ) (Z : Fin n → V) :
    α - ∑ j, q j • Z j = 0 ↔ α = ∑ j, q j • Z j := sub_eq_zero

theorem eigen_residual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : V → V) (lam : ℝ) (v : V) :
    H v - lam • v = 0 ↔ H v = lam • v := sub_eq_zero

theorem zero_eigenstate_no_gap :
    ∃ H : ℝ → ℝ, H 1 - (0:ℝ) * 1 = 0 ∧
      ¬ ∃ gap : ℝ, 0 < gap ∧ ∀ v : ℝ, v ≠ 0 → gap * v^2 ≤ v * H v := by
  refine ⟨fun _ => 0, by norm_num, ?_⟩
  rintro ⟨gap,hg,h⟩
  have hh := h 1 one_ne_zero
  norm_num at hh
  linarith

noncomputable def candidate (t : ℝ) : ℂ := ⟨2-Real.sqrt 2,t⟩

theorem candidate_geometry (t : ℝ) :
    1/2 < (candidate t).re ∧ (candidate t).re < 1 ∧
    1-2*(candidate t).re = 2*Real.sqrt 2-3 ∧ 2*Real.sqrt 2-3 < 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  change 1/2 < 2-Real.sqrt 2 ∧ 2-Real.sqrt 2 < 1 ∧
    1-2*(2-Real.sqrt 2)=2*Real.sqrt 2-3 ∧ 2*Real.sqrt 2-3<0
  have hlow : 1 < Real.sqrt 2 := by nlinarith
  have hhigh : Real.sqrt 2 < 3/2 := by nlinarith
  refine ⟨by linarith,by linarith,by ring,by linarith⟩

theorem candidate_root_signature (t : ℝ) :
    riemannZeta (candidate t)=0 ↔
    (riemannZeta (candidate t)).re=0 ∧ (riemannZeta (candidate t)).im=0 ∧
    ‖riemannZeta (candidate t)‖^2=0 := by
  rw [norm_projection]
  exact ⟨fun h => ⟨(complex_components _).mp h |>.1,(complex_components _).mp h |>.2,h⟩,
    fun h => h.2.2⟩

end ATK.TypedZeroCoexistence

namespace ATK.RHExplosion
structure OffLineZero where
  s : ℂ
  zero : riemannZeta s = 0
  right : 1 / 2 < s.re

theorem explosion_refutes (w : OffLineZero) : ¬ RiemannHypothesis := by
  intro h
  have hn : ∀ n : ℕ, w.s ≠ -2*(n+1) := by
    intro n he
    have hh := congrArg Complex.re he
    push_cast at hh
    simp at hh
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith [w.right]
  have h1 : w.s ≠ 1 := by
    intro he
    have hz := w.zero
    rw [he] at hz
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hz
  have hr := h w.s w.zero (fun ⟨n,he⟩ => hn n he) h1
  linarith [w.right]

theorem rh_iff_no_explosion : RiemannHypothesis ↔ IsEmpty OffLineZero := by
  constructor
  · intro h
    exact ⟨fun w => explosion_refutes w h⟩
  · intro h
    apply ATK.BaezDuarteBridge.riemannHypothesis_of_strip
    intro s hs hs1 hz
    exact h.false ⟨s,hz,hs⟩

theorem explosion_of_not_rh (h : ¬ RiemannHypothesis) : Nonempty OffLineZero := by
  rw [rh_iff_no_explosion, not_isEmpty_iff] at h
  exact h

theorem candidate_zero_refutes_RH (t : ℝ)
    (hz : riemannZeta (ATK.TypedZeroCoexistence.candidate t)=0) : ¬ RiemannHypothesis :=
  explosion_refutes ⟨_,hz,(ATK.TypedZeroCoexistence.candidate_geometry t).1⟩
end ATK.RHExplosion

#print axioms ATK.TypedZeroCoexistence.signature_partition
#print axioms ATK.TypedZeroCoexistence.signature_count
#print axioms ATK.TypedZeroCoexistence.coexistence_example
#print axioms ATK.TypedZeroCoexistence.complex_components
#print axioms ATK.TypedZeroCoexistence.norm_projection
#print axioms ATK.TypedZeroCoexistence.beal_residual
#print axioms ATK.TypedZeroCoexistence.discrete_annulment
#print axioms ATK.TypedZeroCoexistence.beal_nonprimitive_example
#print axioms ATK.TypedZeroCoexistence.functional_annulment
#print axioms ATK.TypedZeroCoexistence.universal_correctness
#print axioms ATK.TypedZeroCoexistence.rank_defect
#print axioms ATK.TypedZeroCoexistence.rank_sha_defect
#print axioms ATK.TypedZeroCoexistence.signed_cancellation_counterexample
#print axioms ATK.TypedZeroCoexistence.cohomology_residual
#print axioms ATK.TypedZeroCoexistence.eigen_residual
#print axioms ATK.TypedZeroCoexistence.zero_eigenstate_no_gap
#print axioms ATK.TypedZeroCoexistence.candidate_geometry
#print axioms ATK.TypedZeroCoexistence.candidate_root_signature
#print axioms ATK.RHExplosion.explosion_refutes
#print axioms ATK.RHExplosion.rh_iff_no_explosion
#print axioms ATK.RHExplosion.explosion_of_not_rh
#print axioms ATK.RHExplosion.candidate_zero_refutes_RH
