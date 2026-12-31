import ATK.BaezDuarteBridge
open scoped BigOperators
noncomputable section
namespace ATK.RHPrefixSpike

def moment (n k : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i, c i * ((k / (i.val + 1) : ℕ) : ℝ)
def slope (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i, c i / (i.val + 1 : ℕ)

theorem moment_snoc (n k : ℕ) (c : Fin n → ℝ) (d : ℝ) :
    moment (n+1) k (Fin.snoc c d) =
      moment n k c + d * ((k/(n+1):ℕ):ℝ) := by
  unfold moment
  rw [Fin.sum_univ_castSucc]
  simp

theorem slope_snoc (n : ℕ) (c : Fin n → ℝ) (d : ℝ) :
    slope (n+1) (Fin.snoc c d) = slope n c + d / (n+1:ℕ) := by
  unfold slope
  rw [Fin.sum_univ_castSucc]
  simp

theorem prefix_exists (n : ℕ) :
    ∃ c : Fin n → ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 + moment n k c = 0 := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun k h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨Fin.snoc c (-(1+moment n (n+1) c)), ?_⟩
    intro k hk1 hk
    rw [moment_snoc]
    by_cases h : k = n+1
    · subst k
      have hn : n+1 ≠ 0 := by omega
      rw [Nat.div_self (by omega : 0 < n+1)]
      simp
    · have hlt : k < n+1 := by omega
      rw [Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero, add_zero]
      exact hc k hk1 (by omega)

theorem prefix_spike (n : ℕ) (K : ℝ) :
    ∃ c : Fin (n+2) → ℝ, slope (n+2) c = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → 1 + moment (n+2) k c = 0) ∧
      1 + moment (n+2) (n+1) c = K := by
  obtain ⟨c,hc⟩ := prefix_exists n
  let d := K-(1+moment n (n+1) c)
  let v : Fin (n+1) → ℝ := Fin.snoc c d
  let e : ℝ := -((n+2:ℕ):ℝ) * slope (n+1) v
  refine ⟨Fin.snoc v e, ?_, ?_, ?_⟩
  · rw [slope_snoc]
    dsimp [e]
    have hne : ((n+2:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  · intro k hk1 hk
    rw [moment_snoc, Nat.div_eq_of_lt (by omega : k < n+2)]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    dsimp [v]
    rw [moment_snoc,Nat.div_eq_of_lt (by omega : k < n+1)]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact hc k hk1 hk
  · rw [moment_snoc, Nat.div_eq_of_lt (by omega : n+1 < n+2)]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    dsimp [v]
    rw [moment_snoc,Nat.div_self (by omega : 0 < n+1)]
    simp [d]
    ring

open ATK.Conditional.Riemann ATK.BaezDuarteBridge
open MeasureTheory Set

theorem res_cell_slope (n k : ℕ) (c : Fin n → ℝ) (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ))) :
    res c t = 1 + moment n k c - slope n c / t := by
  have hcoords := reciprocal_cell_coordinates k (by omega) ht
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht1 : t ≤ 1 := ht.2.trans (by
    simpa using (one_div_le_one_div_of_le zero_lt_one hkR))
  have hchi : chi t = 1 := by
    unfold chi
    have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨hcoords.1, ht1⟩
    simp [hmem]
  unfold res
  rw [hchi]
  have hsum : (∑ i : Fin n, c i * rho (i.val+1) t) =
      slope n c / t - moment n k c := by
    unfold slope moment
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [rho_cell_exact (i.val+1) k (by omega) hcoords.1 hcoords.2]
    rw [mul_sub]
    congr 1
    ring
  rw [hsum]
  ring

theorem prefix_spike_res (n : ℕ) (K : ℝ) :
    ∃ c : Fin (n+2) → ℝ, slope (n+2) c = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), res c t = 0) ∧
      ∀ t ∈ Ioc (1/(((n+1:ℕ):ℝ)+1)) (1/((n+1:ℕ):ℝ)), res c t = K := by
  obtain ⟨c,hs,hp,hK⟩ := prefix_spike n K
  refine ⟨c,hs,?_,?_⟩
  · intro k hk1 hk t ht
    rw [res_cell_slope (n+2) k c hk1 ht, hs, zero_div, sub_zero, hp k hk1 hk]
  · intro t ht
    rw [res_cell_slope (n+2) (n+1) c (by omega) ht, hs, zero_div, sub_zero, hK]

/-- Exact cancellation on an arbitrarily long reciprocal-cell prefix and
    vanishing tail slope do not suffice for global L² defect convergence.
    These are admissible coefficient vectors, not assumed minimizers. -/
theorem prefix_spike_energy (n : ℕ) :
    ∃ c : Fin (n+2) → ℝ, slope (n+2) c = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), res c t = 0) ∧
      1 ≤ residualSq (n+2) c := by
  obtain ⟨c,hs,hp,hK⟩ := prefix_spike_res n (((n+1:ℕ):ℝ)+1)
  refine ⟨c,hs,hp,?_⟩
  rw [residualSq_eq_res]
  let a : ℝ := ((n+1:ℕ):ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : 1/(a+1) ≤ 1/a :=
    one_div_le_one_div_of_le ha (by linarith)
  have hsubset : Ioc (1/(a+1)) (1/a) ⊆ Ioi (0:ℝ) :=
    fun t ht => lt_trans (by positivity) ht.1
  have hi := (integrable_res_sq c).mono_set hsubset
  have heq : (∫ t in Ioc (1/(a+1)) (1/a), res c t ^ 2) =
      ∫ _t in Ioc (1/(a+1)) (1/a), (a+1)^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change res c t ^ 2 = (a+1)^2
    rw [hK t ht]
  have hlen : 0 ≤ 1/a - 1/(a+1) := sub_nonneg.mpr hab
  calc
    1 ≤ (a+1)^2 * (1/a - 1/(a+1)) := by
      have h0 : a ≠ 0 := ne_of_gt ha
      have h1 : a+1 ≠ 0 := by positivity
      have h : (a+1)^2 * (1/a - 1/(a+1)) = (a+1)/a := by
        field_simp
        <;> ring
      rw [h]
      apply (le_div_iff₀ ha).2
      linarith
    _ = (∫ _t in Ioc (1/(a+1)) (1/a), (a+1)^2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hlen, smul_eq_mul, mul_comm]
    _ = (∫ t in Ioc (1/(a+1)) (1/a), res c t ^ 2) := heq.symm
    _ ≤ _ := setIntegral_mono_set (integrable_res_sq c) (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsubset)

theorem slope_eq_tailS (n : ℕ) (c : Fin n → ℝ) : slope n c = tailS c := by
  unfold slope tailS
  push_cast
  rfl

theorem prefix_spike_tail_energy (n : ℕ) :
    ∃ c : Fin (n+2) → ℝ, (∀ t > 1, res c t = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), res c t = 0) ∧
      1 ≤ residualSq (n+2) c := by
  obtain ⟨c,hs,hp,he⟩ := prefix_spike_energy n
  refine ⟨c,?_,hp,he⟩
  intro t ht
  rw [res_of_gt_one c ht, ← slope_eq_tailS, hs, neg_zero, zero_div]

#print axioms moment_snoc
#print axioms slope_snoc
#print axioms prefix_exists
#print axioms prefix_spike
#print axioms res_cell_slope
#print axioms prefix_spike_res
#print axioms prefix_spike_energy
end ATK.RHPrefixSpike

#print axioms ATK.RHPrefixSpike.slope_eq_tailS
#print axioms ATK.RHPrefixSpike.prefix_spike_tail_energy
