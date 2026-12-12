import ATK.NS_YM_Contraction

example (n : ℕ) : ATK.NS_YM_Contraction.grid 1 0 n ∈ Set.Ico 0 1 :=
  ATK.NS_YM_Contraction.grid_mem (by norm_num [Set.mem_Ico]) n

example (T : ℝ) (t : ℝ) (ht : t ∈ Set.Ico 0 T) : (1 : ℝ) ≤ 1 := by
  exact ATK.NS_YM_Contraction.uniform_bound (d := 0) (K := 1) (y := fun _ => 1)
    (by norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; norm_num) t ht
