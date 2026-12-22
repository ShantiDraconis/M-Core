import Mathlib

namespace SUFL.PublicClosure

theorem residual_exclusion {X : Type*} (R : X → ℝ)
    (Adm Bad : Set X) (d b : ℝ)
    (ha : ∀ x ∈ Adm, R x ≤ d)
    (hb : ∀ x ∈ Bad, b ≤ R x)
    (h : d < b) : Adm ∩ Bad = ∅ := by
  ext x
  constructor
  · intro hx
    exact (not_lt_of_ge (le_trans (hb x hx.2) (ha x hx.1)) h).elim
  · intro hx
    exact hx.elim

theorem relative_margin {d b e : ℝ} (h : e < b - d) :
    d + e < b := by linarith

theorem normalized_step {d dn b bn a e : ℝ}
    (hb : 0 < b) (hbn : 0 < bn)
    (h : dn ≤ (1-a)*d+e) :
    dn / bn ≤ ((1-a)*b/bn)*(d/b)+e/bn := by
  calc
    dn / bn ≤ ((1-a)*d+e)/bn := div_le_div_of_nonneg_right h hbn.le
    _ = _ := by field_simp [ne_of_gt hb, ne_of_gt hbn]

theorem forward_margin {q g a f : ℝ}
    (hq : q ≤ 1) (hg : 0 ≤ g) (ha : 0 ≤ 1-a)
    (hf : g*((1-a)+f) < 1) :
    g*((1-a)*q+f) < 1 := by
  have h := mul_le_mul_of_nonneg_left hq ha
  have h' := mul_le_mul_of_nonneg_left (add_le_add_right h f) hg
  simpa only [mul_one] using lt_of_le_of_lt h' hf

theorem terminal_persistence (Q : Prop) (Bad : ℕ → Prop)
    (hp : ¬ Q → ∀ m, ∃ n ≥ m, Bad n)
    (he : ∃ m, ∀ n ≥ m, ¬ Bad n) : Q := by
  classical
  by_contra hn
  obtain ⟨m, hm⟩ := he
  obtain ⟨n, hn', hb⟩ := hp hn m
  exact hm n hn' hb

theorem exact_threshold (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) < (n : ℝ)^2 := by
  have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

#print axioms residual_exclusion
#print axioms relative_margin
#print axioms normalized_step
#print axioms forward_margin
#print axioms terminal_persistence
#print axioms exact_threshold

end SUFL.PublicClosure
