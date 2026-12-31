import ATK.RHBilateralCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
namespace ATK.RHBilateralCore
variable (D : ℕ → ℝ)

theorem loss_nonnegative (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D) (n : ℕ) :
    0 ≤ loss D n := by
  unfold loss
  by_cases h : D n = 0
  · simp [h]
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ (lt_of_le_of_ne (hD n) (Ne.symm h))).mpr
    simpa using hmono (Nat.le_succ n)

theorem block_loss_step (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D)
    {a n : ℕ} (han : a ≤ n) :
    D n - D (n+1) ≤ D a * loss D n := by
  by_cases h : D n = 0
  · have hz : D (n+1) = 0 := le_antisymm (by simpa [h] using hmono (Nat.le_succ n)) (hD _)
    simp [loss,h,hz,hD a]
  · have hp := lt_of_le_of_ne (hD n) (Ne.symm h)
    calc
      D n - D (n+1) = D n * loss D n := by
        unfold loss
        field_simp
      _ ≤ D a * loss D n :=
        mul_le_mul_of_nonneg_right (hmono han) (loss_nonnegative D hD hmono n)

theorem block_loss_bound (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D)
    (a k : ℕ) :
    D a - D (a+k) ≤ D a * (accumulated D (a+k) - accumulated D a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := block_loss_step D hD hmono (a:=a) (n:=a+k) (by omega)
    rw [Nat.add_succ, accumulated]
    nlinarith

theorem half_loss_block (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D)
    (happrox : Approximation D) (a : ℕ) :
    ∃ N, a ≤ N ∧ accumulated D a + 1/2 ≤ accumulated D N := by
  by_cases hz : D a = 0
  · refine ⟨a+1,Nat.le_succ a,?_⟩
    rw [accumulated, loss, hz]
    simp
    linarith
  · have hp : 0 < D a := lt_of_le_of_ne (hD a) (Ne.symm hz)
    obtain ⟨n,hn⟩ := happrox (D a/2) (by linarith)
    let N := max a n
    have hnN : n ≤ N := le_max_right _ _
    have haN : a ≤ N := le_max_left _ _
    have hN : D N < D a/2 := lt_of_le_of_lt (hmono hnN) hn
    have hb := block_loss_bound D hD hmono a (N-a)
    rw [Nat.add_sub_of_le haN] at hb
    refine ⟨N,haN,?_⟩
    by_contra h
    have hs : accumulated D N - accumulated D a < 1/2 := by linarith
    have hmul := mul_lt_mul_of_pos_left hs hp
    nlinarith

theorem approximation_implies_unbounded_loss (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D)
    (happrox : Approximation D) : ∀ B : ℝ, ∃ N, B < accumulated D N := by
  have hnat : ∀ m : ℕ, ∃ N, (m : ℝ)/2 ≤ accumulated D N := by
    intro m
    induction m with
    | zero => exact ⟨0,by simp [accumulated]⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨N,_,hN⟩ := half_loss_block D hD hmono happrox a
      exact ⟨N,by push_cast; linarith⟩
  intro B
  obtain ⟨m,hm⟩ := exists_nat_gt (2*B)
  obtain ⟨N,hN⟩ := hnat m
  exact ⟨N,by linarith⟩

theorem approximation_iff_unbounded_loss (hD : ∀ n, 0 ≤ D n) (hmono : Antitone D) :
    Approximation D ↔ (∀ B : ℝ, ∃ N, B < accumulated D N) :=
  ⟨approximation_implies_unbounded_loss D hD hmono,
   unbounded_loss_implies_approximation D hmono⟩

#print axioms loss_nonnegative
#print axioms block_loss_step
#print axioms block_loss_bound
#print axioms half_loss_block
#print axioms approximation_implies_unbounded_loss
#print axioms approximation_iff_unbounded_loss
end ATK.RHBilateralCore
