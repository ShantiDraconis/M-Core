import ATK.Termos

namespace ATK.AtlasInvariants

theorem reciprocal_circle (u v s : ℝ) (h : u = s * (u^2 + v^2)) :
    2*u - u^2 - v^2 = (2*s-1)*(u^2+v^2) := by
  linear_combination 2*h

theorem critical_iff (u v s : ℝ) (hn : u^2+v^2 ≠ 0)
    (h : u = s*(u^2+v^2)) :
    2*u = u^2+v^2 ↔ s = 1/2 := by
  constructor
  · intro he
    have hz : (2*s-1)*(u^2+v^2)=0 := by
      rw [← reciprocal_circle u v s h]
      linarith
    rcases mul_eq_zero.mp hz with hz | hz
    · linarith
    · exact (hn hz).elim
  · intro hs
    rw [hs] at h
    linarith

theorem capture_step (r q a : ℝ) (h : q ≤ (1-a)*r) :
    a*r ≤ r-q := by linarith

theorem enstrophy_balance (d s z nu : ℝ) (h : d/2 + nu*z = s) :
    d ≤ 2 * max (s-nu*z) 0 := by
  have hm := le_max_left (s-nu*z) (0:ℝ)
  linarith

theorem separation {L : Type*} (P NP C : Set L)
    (hp : P ⊆ C) (hn : ¬ NP ⊆ C) : P ≠ NP := by
  intro he
  apply hn
  rw [← he]
  exact hp

theorem dimension_residual (d r : ℕ) (h : r ≤ d) :
    d-r = 0 ↔ d=r := by omega

theorem bsd_two_residuals (a b : ℝ) :
    a^2+b^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem uniform_gap_transfer (delta g : ℝ) (h : 0 < delta) (hg : delta ≤ g) :
    0 < g := lt_of_lt_of_le h hg

theorem all_axes (P : Fin 8 → Prop) (h : ∀ i, P i) :
    ¬ ∃ i, ¬ P i := by
  rintro ⟨i, hi⟩
  exact hi (h i)

#print axioms reciprocal_circle
#print axioms critical_iff
#print axioms capture_step
#print axioms enstrophy_balance
#print axioms separation
#print axioms dimension_residual
#print axioms bsd_two_residuals
#print axioms uniform_gap_transfer
#print axioms all_axes
end ATK.AtlasInvariants
