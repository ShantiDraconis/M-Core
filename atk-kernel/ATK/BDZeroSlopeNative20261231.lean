import ATK.BaezDuarteBridge
import ATK.BDMobiusSeriesTail20261231
import ATK.BDTwoCorrection20261231

/-! Minimal-import native L² bridge. This avoids GramSchur and uses
only the existing exact native reciprocal-cell coordinates. The statement
covers every zero-slope finite coefficient vector, not merely the corrected
Möbius prefix. -/
open MeasureTheory Set Filter Topology
open ATK.Conditional.Riemann ATK.BaezDuarteBridge
open ATK.BDMobiusArithmetic ATK.RiemannFaithful

namespace ATK.BDZeroSlopeNative

theorem native_res_on_cell {N : ℕ} (c : Fin N → ℝ)
    (hs : harmonic c = 0) (k : ℕ) (hk : 0 < k)
    {t : ℝ} (ht : t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ))) :
    res c t = mobiusIntercept c k := by
  obtain ⟨ht0,hc⟩ := reciprocal_cell_coordinates k hk ht
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht1 : t ≤ 1 := ht.2.trans (by exact (div_le_iff₀ (by positivity : 0 < (k:ℝ))).2 (by linarith))
  unfold res mobiusIntercept
  rw [chi_of_mem ⟨ht0,ht1⟩]
  have hterm (d : Fin N) : c d * rho (d.val+1) t =
      (c d/((d.val:ℝ)+1))/t-c d*((k/(d.val+1):ℕ):ℝ) := by
    rw [rho_cell_exact _ k (Nat.succ_pos _) ht0 hc, Nat.cast_succ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  change 1 - (harmonic c / t-_) = _
  rw [hs, zero_div]
  ring

theorem native_cell_weight {N : ℕ} (c : Fin N → ℝ)
    (hs : harmonic c = 0) (k : ℕ) (hk : 0 < k) :
    (∫ t in Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), res c t^2) =
      mobiusIntercept c k^2 / ((k:ℝ)*((k:ℝ)+1)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hab : 1/((k:ℝ)+1) ≤ 1/(k:ℝ) := one_div_le_one_div_of_le hkR (by linarith)
  have he : (∫ t in Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), res c t^2) =
      ∫ t in Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), mobiusIntercept c k^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change res c t^2 = mobiusIntercept c k^2
    rw [native_res_on_cell c hs k hk ht]
  rw [he]
  simp only [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  field_simp
  ring

/-- Exact finite cells followed by genuine origin-tail integral. -/
theorem native_cut_series {N : ℕ} (c : Fin N → ℝ) (hs : harmonic c = 0)
    (M : ℕ) :
    residualSq N c =
      (∑ j ∈ Finset.range M, mobiusIntercept c (1+j)^2 /
        (((1+j:ℕ):ℝ)*(((1+j:ℕ):ℝ)+1))) +
      ∫ t in Ioc (0:ℝ) (1/((M:ℝ)+1)), res c t^2 := by
  have ht : tailS c = 0 := hs
  induction M with
  | zero =>
    rw [residualSq_head_tail_exact, ht]
    simp
  | succ M ih =>
    let a : ℝ := 1/((M:ℝ)+2)
    let b : ℝ := 1/((M:ℝ)+1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : a ≤ b := by dsimp [a,b]; apply one_div_le_one_div_of_le <;> linarith
    have h := integrable_res_sq c
    have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl : Disjoint (Ioc (0:ℝ) a) (Ioc a b))
      measurableSet_Ioc
      (h.mono_set Ioc_subset_Ioi_self)
      (h.mono_set (fun t ht => lt_trans ha ht.1))
    rw [Ioc_union_Ioc_eq_Ioc ha.le hab] at hu
    have hcell : (∫ t in Ioc a b, res c t^2) =
      mobiusIntercept c (1+M)^2/(((1+M:ℕ):ℝ)*(((1+M:ℕ):ℝ)+1)) := by
      have h' := native_cell_weight c hs (1+M) (by omega)
      convert h' using 2 <;> dsimp [a,b] <;> push_cast <;> ring
    rw [ih, Finset.sum_range_succ, Nat.cast_succ,
      show (M:ℝ)+1+1=(M:ℝ)+2 by ring]
    change _ + (∫ t in Ioc (0:ℝ) b, res c t^2) =
      _ + (∫ t in Ioc (0:ℝ) a, res c t^2)
    rw [hu,hcell]
    ring

theorem native_tail_inter_empty :
    (⋂ m : ℕ, Ioc (0:ℝ) (1/((m:ℝ)+1))) = ∅ := by
  ext t
  simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false]
  intro h
  have ht := (h 0).1
  obtain ⟨m,hm⟩ := exists_nat_gt (1/t)
  have h1 := (div_lt_iff₀ ht).mp hm
  have h2 := (le_div_iff₀ (show 0 < (m:ℝ)+1 by positivity)).mp (h m).2
  nlinarith

theorem native_tail_antitone :
    Antitone (fun m : ℕ => Ioc (0:ℝ) (1/((m:ℝ)+1))) := by
  intro a b hab t ht
  refine ⟨ht.1, ht.2.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hab

theorem native_tail_tendsto_zero {N : ℕ} (c : Fin N → ℝ) :
    Tendsto (fun M : ℕ => ∫ t in Ioc (0:ℝ) (1/((M:ℝ)+1)), res c t ^ 2)
      atTop (𝓝 0) := by
  have ht := tendsto_setIntegral_of_antitone
    (f := fun t : ℝ => res c t ^ 2) (μ := volume)
    (s := fun m : ℕ => Ioc (0:ℝ) (1/((m:ℝ)+1)))
    (fun _ => measurableSet_Ioc) native_tail_antitone
    ⟨0, (integrable_res_sq c).mono_set Ioc_subset_Ioi_self⟩
  simpa only [native_tail_inter_empty, setIntegral_empty] using ht

/-- All zero-slope candidates: the exact weighted series is summable and
equals the actual native L² energy. -/
theorem native_exact_series {N : ℕ} (c : Fin N → ℝ) (hs : harmonic c = 0) :
    residualSq N c =
      ∑' j : ℕ, mobiusIntercept c (1+j)^2 /
        (((1+j:ℕ):ℝ)*(((1+j:ℕ):ℝ)+1)) := by
  let f : ℕ → ℝ := fun j => mobiusIntercept c (1+j)^2 /
        (((1+j:ℕ):ℝ)*(((1+j:ℕ):ℝ)+1))
  have hsum : Summable f := by
    apply summable_of_sum_range_le (c := residualSq N c) (fun j => by dsimp [f]; positivity)
    intro m
    have hc := native_cut_series c hs m
    have hnon : 0 ≤ ∫ t in Ioc (0:ℝ) (1/((m:ℝ)+1)), res c t^2 :=
      setIntegral_nonneg measurableSet_Ioc (fun t ht => sq_nonneg _)
    change residualSq N c = (∑ j ∈ Finset.range m, f j) + _ at hc
    linarith
  have ht := hsum.hasSum.tendsto_sum_nat.add (native_tail_tendsto_zero c)
  rw [add_zero] at ht
  have hc : Tendsto (fun _ : ℕ => residualSq N c) atTop (𝓝 (∑' j, f j)) := by
    apply ht.congr'
    exact Eventually.of_forall (fun m => (native_cut_series c hs m).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hc

#print axioms native_res_on_cell
#print axioms native_cell_weight
#print axioms native_cut_series
#print axioms native_tail_inter_empty
#print axioms native_tail_antitone
#print axioms native_tail_tendsto_zero
#print axioms native_exact_series
end ATK.BDZeroSlopeNative
