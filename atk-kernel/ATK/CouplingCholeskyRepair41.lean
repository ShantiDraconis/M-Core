import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.FinCases

open Matrix BigOperators

/- Exact source slices from Unified/Kernel.lean and Unified/Coupling/PosDefCert.lean.
   The original placeholders and bridge axioms are not imported. -/
namespace Unified
abbrev N : Nat := 38
abbrev ι : Type := Fin N
abbrev Coupling : Type := Matrix ι ι ℝ
def Symmetric (C : Coupling) : Prop := ∀ i j, C i j = C j i
def PosDef (C : Coupling) : Prop := Matrix.PosDef C

namespace Coupling.Certificate
def C_rational : Matrix ι ι ℚ :=
  fun i j =>
    if i = j then 1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1/10
    else 1/100

noncomputable def C_from_rational : Coupling :=
  fun i j => (C_rational i j : ℝ)

structure CholeskyCert where
  L : Matrix ι ι ℚ
  L_lower : ∀ i j, i < j → L i j = 0
  decomp : C_rational = L.transpose * L
  L_invertible : ∀ i, L i i ≠ 0

set_option maxHeartbeats 3000000 in
theorem no_rational_square_99_100 (q : ℚ) : q*q ≠ 99/100 := by
  intro h
  have hn : ¬ IsSquare (99/100 : ℚ) := by norm_num
  exact hn ⟨q,h.symm⟩

/-- Exact original rational certificate is impossible, already on the last two columns. -/
theorem no_cholesky_cert : ¬ Nonempty CholeskyCert := by
  rintro ⟨cert⟩
  let a : ι := 36
  let b : ι := 37
  have hab : a < b := by decide
  have hb (k : ι) (hk : k ≠ b) : k < b := by
    change k.val < 37
    have hk' : k.val ≠ 37 := fun he => hk (Fin.ext he)
    have hlt : k.val < 38 := k.isLt
    omega
  have ha (k : ι) (hka : k ≠ a) (hkb : k ≠ b) : k < a := by
    change k.val < 36
    have hka' : k.val ≠ 36 := fun he => hka (Fin.ext he)
    have hkb' : k.val ≠ 37 := fun he => hkb (Fin.ext he)
    have hlt : k.val < 38 := k.isLt
    omega
  have eBB : (1 : ℚ) = cert.L b b * cert.L b b := by
    have eq := congrFun (congrFun cert.decomp b) b
    change C_rational b b = ∑ k : ι, cert.L k b * cert.L k b at eq
    rw [Finset.sum_eq_single b] at eq
    · simpa [C_rational] using eq
    · intro k _ hk
      rw [cert.L_lower k b (hb k hk), zero_mul]
    · simp
  have eAB : (1/10 : ℚ) = cert.L b a * cert.L b b := by
    have eq := congrFun (congrFun cert.decomp a) b
    change C_rational a b = ∑ k : ι, cert.L k a * cert.L k b at eq
    rw [Finset.sum_eq_single b] at eq
    · simpa [C_rational, a, b] using eq
    · intro k _ hk
      rw [cert.L_lower k b (hb k hk), mul_zero]
    · simp
  have eAA : (1 : ℚ) = cert.L a a * cert.L a a + cert.L b a * cert.L b a := by
    have eq := congrFun (congrFun cert.decomp a) a
    change C_rational a a = ∑ k : ι, cert.L k a * cert.L k a at eq
    have hs : (∑ k : ι, cert.L k a * cert.L k a) =
        ∑ k ∈ ({a,b} : Finset ι), cert.L k a * cert.L k a := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
        have hka : k ≠ a := fun h => hk (by simp [h])
        have hkb : k ≠ b := fun h => hk (by simp [h])
        rw [cert.L_lower k a (ha k hka hkb), zero_mul])
    rw [hs, Finset.sum_pair (ne_of_lt hab)] at eq
    simpa [C_rational] using eq
  have hs : cert.L b a * cert.L b a = 1/100 := by
    have hh := congrArg (fun x : ℚ => x*x) eAB
    calc
      cert.L b a * cert.L b a = (cert.L b a * cert.L b a) * (cert.L b b * cert.L b b) := by rw [← eBB, mul_one]
      _ = (cert.L b a * cert.L b b) * (cert.L b a * cert.L b b) := by ring
      _ = 1/100 := by rw [← eAB]; norm_num
  apply no_rational_square_99_100 (cert.L a a)
  linarith

/-- Off-diagonal coefficients of the original matrix. -/
def Wq (i j : ι) : ℚ := if i = j then 0 else C_rational i j

noncomputable def W (i j : ι) : ℝ := Wq i j

theorem Wq_nonneg (i j : ι) : 0 ≤ Wq i j := by
  unfold Wq C_rational
  split_ifs <;> norm_num

theorem Wq_symm (i j : ι) : Wq i j = Wq j i := by
  simp only [Wq, C_rational, eq_comm, or_comm]

/- Original 38×38 matrix: sum of off-diagonal entries at most 0.55. -/
theorem sum_indicator (P : ι → Prop) [DecidablePred P] (c : ℝ) :
    (∑ j : ι, if P j then c else 0) =
      ((Finset.univ.filter P).card : ℝ)*c := by
  rw [← Finset.sum_filter]
  simp

theorem W_row_bound (i : ι) : ∑ j : ι, W i j ≤ (55/100 : ℝ) := by
  have hpt (j : ι) : W i j ≤
      (if j ≠ i then (1/100:ℝ) else 0) +
      (if i.val+1=j.val then (9/100:ℝ) else 0) +
      (if j.val+1=i.val then (9/100:ℝ) else 0) := by
    by_cases h : i=j
    · subst j
      simp [W, Wq]
    · by_cases h1 : i.val+1=j.val <;> by_cases h2 : j.val+1=i.val <;>
         norm_num [W, Wq, C_rational, h, Ne.symm h, h1, h2]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hpt j)
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_indicator, sum_indicator, sum_indicator] at hsum
  have hbase : (Finset.univ.filter (fun j : ι => j ≠ i)).card = 37 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [N]
  have hleft : (Finset.univ.filter (fun j : ι => i.val+1=j.val)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    simp at ha hb
    omega
  have hright : (Finset.univ.filter (fun j : ι => j.val+1=i.val)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    simp at ha hb
    omega
  rw [hbase] at hsum
  have hleft' : ((Finset.univ.filter (fun j : ι => i.val+1=j.val)).card : ℝ) ≤ 1 := by exact_mod_cast hleft
  have hright' : ((Finset.univ.filter (fun j : ι => j.val+1=i.val)).card : ℝ) ≤ 1 := by exact_mod_cast hright
  linarith

theorem W_nonneg (i j : ι) : 0 ≤ W i j := by
  unfold W
  exact_mod_cast Wq_nonneg i j

theorem W_symm (i j : ι) : W i j = W j i := by rw [W, W, Wq_symm]

theorem C_entry (i j : ι) : C_from_rational i j = (if i=j then 1 else 0) + W i j := by
  by_cases h : i=j <;> simp [C_from_rational, C_rational, W, Wq, h]

theorem C_symm (i j : ι) : C_from_rational i j = C_from_rational j i := by
  rw [C_entry, C_entry, W_symm]
  simp [eq_comm]

theorem offdiag_lower (x : ι → ℝ) :
    -(∑ i : ι, (∑ j : ι, W i j) * x i^2) ≤
      ∑ i : ι, ∑ j : ι, W i j * x i * x j := by
  have hp (i j : ι) : -(W i j * (x i^2+x j^2) / 2) ≤ W i j*x i*x j := by
    nlinarith [mul_nonneg (W_nonneg i j) (sq_nonneg (x i+x j))]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hp i j
  have e : (∑ i : ι, ∑ j : ι, -(W i j * (x i^2+x j^2) / 2)) =
        -(∑ i : ι, (∑ j : ι, W i j) * x i^2) := by
    simp only [Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, div_eq_mul_inv,
      ← Finset.sum_mul]
    congr 1
    have hswap : (∑ i : ι, ∑ j : ι, W i j * x j ^ 2) =
        ∑ i : ι, (∑ j : ι, W i j) * x i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [W_symm i j]
    rw [hswap]
    ring
  rwa [e] at hh

theorem energy_lower (x : ι → ℝ) :
    (45/100:ℝ) * (∑ i : ι, x i ^ 2) ≤ x ⬝ᵥ (C_from_rational *ᵥ x) := by
  have hr : (∑ i : ι, (∑ j : ι, W i j) * x i^2) ≤ (55/100:ℝ) * (∑ i : ι, x i^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (W_row_bound i) (sq_nonneg _)
  have e : x ⬝ᵥ (C_from_rational *ᵥ x) =
      (∑ i : ι, x i^2) + ∑ i : ι, ∑ j : ι, W i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, C_entry, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [e]
  linarith [offdiag_lower x]

/-- Unconditional replacement for the original impossible rational Cholesky route. -/
theorem posdef_direct : PosDef C_from_rational := by
  unfold PosDef
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, C_symm]
  · intro x hx
    have hx' : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hx'
    have hsum : 0 < ∑ j : ι, x j^2 := by
      apply Finset.sum_pos'
      · intro j _; exact sq_nonneg _
      · exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    have h := energy_lower x
    have hpos : 0 < (45/100:ℝ) * (∑ i : ι, x i^2) := mul_pos (by norm_num) hsum
    simpa using lt_of_lt_of_le hpos h

/-- Replay of the original consumer, no use of the missing certificate. -/
theorem posdef_from_cholesky (_cert : CholeskyCert) : PosDef C_from_rational := posdef_direct

/-- Same signature as the original symmetry consumer. -/
theorem symmetric_from_cholesky (_cert : CholeskyCert) : Symmetric C_from_rational := C_symm

/-- Repaired export: original Sigma over Prop was ill-typed; use a subtype. -/
noncomputable def C_certified : {C : Coupling // PosDef C} :=
  ⟨C_from_rational, posdef_direct⟩


end Coupling.Certificate
end Unified

#print axioms Unified.Coupling.Certificate.no_rational_square_99_100
#print axioms Unified.Coupling.Certificate.no_cholesky_cert

#print axioms Unified.Coupling.Certificate.W_row_bound
#print axioms Unified.Coupling.Certificate.offdiag_lower
#print axioms Unified.Coupling.Certificate.energy_lower
#print axioms Unified.Coupling.Certificate.posdef_direct
#print axioms Unified.Coupling.Certificate.posdef_from_cholesky

#print axioms Unified.Coupling.Certificate.Wq_nonneg
#print axioms Unified.Coupling.Certificate.Wq_symm
#print axioms Unified.Coupling.Certificate.sum_indicator
#print axioms Unified.Coupling.Certificate.W_nonneg
#print axioms Unified.Coupling.Certificate.W_symm
#print axioms Unified.Coupling.Certificate.C_entry
#print axioms Unified.Coupling.Certificate.C_symm
#print axioms Unified.Coupling.Certificate.symmetric_from_cholesky
#print axioms Unified.Coupling.Certificate.C_certified
