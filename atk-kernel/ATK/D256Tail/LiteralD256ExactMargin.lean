import ATK.D256Tail.LiteralD256ConsumerReplay
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupedFixed_literal_hi_exact :
    (groupedFixed Adata Bdata PCdata E2data E1data E0data).hi =
       991745304319233362299976655647 := by
  unfold groupedFixed
  rw [hi_add, endpoint_hi, hi_isum]
  have hsum : (∑ k ∈ range 256,
     (add (prefixRow Adata Bdata (k+1)) (tailRow Adata Bdata (k+1))).hi) =
    ∑ k ∈ range 256, rowHiValues.getD k 0 := by
    exact Finset.sum_congr rfl fun k hk => every_row_hi k (mem_range.mp hk)
  rw [hsum]
  decide +kernel

theorem groupedFixed_actual_hi_exact :
    (groupedFixed grid1Int grid0Int prefixConstInt end2Int end1Int end0Int).hi =
      991745304319233362299976655647 := by
  have hA : Adata=grid1Int := funext Adata_eq_standalone
  have hB : Bdata=grid0Int := by funext k a; exact Bdata_eq k a
  obtain ⟨hp,h2,h1,h0⟩ := endpoint_coefficients_fast
  rw [←hA,←hB,←hp,←h2,←h1,←h0]
  exact groupedFixed_literal_hi_exact

theorem actual_quad_hi_bound :
    ATK.OmegaGramRho.quad (approxG 256) historicalC ≤
      (991745304319233362299976655647:ℝ)/10^30 := by
  have H := groupedFixed_correct.2
  rw [groupedFixed_actual_hi_exact] at H
  unfold precision at H
  norm_num at H
  linarith

theorem integer_margin :
    991745306206800000000000000000 -
      (groupedFixed grid1Int grid0Int prefixConstInt end2Int end1Int end0Int).hi =
      1887566637700023344353 := by
  rw [groupedFixed_actual_hi_exact]
  decide +kernel

#print axioms actual_quad_hi_bound
#print axioms integer_margin
end ATK.D256Tail.Scaled.LiteralRows
