import ATK.CompressionAudit
import ATK.Fichas
import Mathlib.Tactic.Push
namespace ATK.CompressionTransport
open ATK.Fichas

-- The historical AntiProduto is instantiated with actual violating indices.
def antiBound {ι : Type} (a b : ι → ℝ) (r : ℝ) :
    AntiProduto (∀ i, a i * r ≤ b i) where
  W := {i : ι // b i < a i * r}
  refuta := fun w h => (not_lt_of_ge (h w.val)) w.property
  completo := by
    intro h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact ⟨⟨i,hi⟩⟩

theorem violation_iff_no_bound {ι : Type} (a b : ι → ℝ) (r : ℝ) :
    (¬ ∀ i, a i * r ≤ b i) ↔ ∃ i, b i < a i * r := by
  push_neg
  rfl

theorem exclusion_via_historical {ι : Type} (a b : ι → ℝ) (r : ℝ)
    (bound : ∀ i, a i * r ≤ b i)
    (escape : 0 < r → ∃ i, b i < a i * r) : r ≤ 0 := by
  by_contra hr
  obtain ⟨i, hi⟩ := escape (lt_of_not_ge hr)
  let P : Produto (∀ i, a i * r ≤ b i) (∀ i, a i * r ≤ b i) := ⟨id⟩
  exact contrapositivo P (antiBound a b r) ⟨i,hi⟩ bound

-- Under the established bound, the escape condition is already equivalent to
-- the terminal sign assertion. This prevents accidental circular certification.
theorem escape_iff_terminal_of_bound {ι : Type} (a b : ι → ℝ) (r : ℝ)
    (bound : ∀ i, a i * r ≤ b i) :
    (0 < r → ∃ i, b i < a i * r) ↔ r ≤ 0 := by
  constructor
  · exact exclusion_via_historical a b r bound
  · intro hr hp
    exact (not_lt_of_ge hr hp).elim

-- Exact arithmetic compression, preserving the dimension correction.
theorem arithmetic_compressed {ι : Type}
    (D n m h e δ : ι → ℝ) (r : ℝ)
    (bounds : ∀ i, D i * (h i - 3 * e i) ≤ n i * (h i - m i * r + e i) + 2 * δ i)
    (escape : 0 < r → ∃ i, (3 * D i + n i) * e i + 2 * δ i -
      (D i - n i) * h i < n i * m i * r) : r ≤ 0 := by
  apply exclusion_via_historical (fun i => n i * m i)
    (fun i => (3 * D i + n i) * e i + 2 * δ i - (D i - n i) * h i) r
  · intro i
    exact (ATK.CompressionAudit.balance (D i) (n i) (m i) (h i) (e i) (δ i) r).mp (bounds i)
  · exact escape

-- A single independent index is enough if its entire budget is nonpositive.
theorem one_index_zero_budget (a b r : ℝ) (ha : 0 < a)
    (hbound : a * r ≤ b) (hb : b ≤ 0) : r ≤ 0 := by
  by_contra hr
  have hp := mul_pos ha (lt_of_not_ge hr)
  linarith

theorem one_index_zero_arithmetic (D n m h e δ r : ℝ)
    (ha : 0 < n*m)
    (hbound : D*(h-3*e) ≤ n*(h-m*r+e)+2*δ)
    (hz : (3*D+n)*e+2*δ ≤ (D-n)*h) : r ≤ 0 := by
  apply one_index_zero_budget (n*m) ((3*D+n)*e+2*δ-(D-n)*h) r ha
  · exact (ATK.CompressionAudit.balance D n m h e δ r).mp hbound
  · linarith

-- Purely algebraic counterexample: a positive residual is compatible with
-- the balance alone. Therefore the arithmetic escape cannot be dropped.
theorem balance_alone_insufficient :
    ∃ D n m h e δ r : ℝ, 0 < r ∧ 0 < n*m ∧ 0 ≤ D-n ∧ 0 ≤ h ∧ 0 ≤ e ∧ 0 ≤ δ ∧
      D*(h-3*e) ≤ n*(h-m*r+e)+2*δ := by
  refine ⟨1,1,1,0,1,0,1, ?_⟩
  norm_num

#print axioms antiBound
#print axioms violation_iff_no_bound
#print axioms exclusion_via_historical
#print axioms escape_iff_terminal_of_bound
#print axioms arithmetic_compressed
#print axioms one_index_zero_budget
#print axioms one_index_zero_arithmetic
#print axioms balance_alone_insufficient
end ATK.CompressionTransport
