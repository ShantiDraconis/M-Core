import ATK.Intersections.HodgeLDAR
import ATK.Intersections.NS_YM_Contraction

namespace ATK.Intersections.ResidualTransportLemmas

theorem span_annihilation {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (r : V) (S : Set V)
    (h : ∀ s ∈ S, Q r s = 0) :
    ∀ z ∈ Submodule.span ℚ S, Q r z = 0 := by
  intro z hz
  have hs : Submodule.span ℚ S ≤ LinearMap.ker (Q r) :=
    Submodule.span_le.mpr (fun s hs => LinearMap.mem_ker.mpr (h s hs))
  exact LinearMap.mem_ker.mp (hs hz)

theorem detector_in_generators {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (r : V) (S : Set V)
    (z : V) (hz : z ∈ Submodule.span ℚ S) (hn : Q r z ≠ 0) :
    ∃ s ∈ S, Q r s ≠ 0 := by
  by_contra h
  push Not at h
  exact hn (span_annihilation Q r S h z hz)

theorem recurrence_growth (b : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hr : ∀ n, b n ^ 2 ≤ b (n+1)) :
    ∀ n, b 0 ^ (2^n : ℕ) ≤ b n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (2 : ℕ), pow_mul]
    exact le_trans (by nlinarith [pow_nonneg (hb 0) (2^n : ℕ)]) (hr n)

end ATK.Intersections.ResidualTransportLemmas

#print axioms ATK.Intersections.ResidualTransportLemmas.span_annihilation
#print axioms ATK.Intersections.ResidualTransportLemmas.detector_in_generators
#print axioms ATK.Intersections.ResidualTransportLemmas.recurrence_growth
