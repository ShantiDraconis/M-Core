import ATK.D256Tail.GramQuadraticEnvelope
open Finset
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ATK.D256Tail
open ATK.Conditional.Riemann (DN)
/-- Historical exact four-decimal coefficient vector. Source commit
686d7c8e8780b65754a6cf35f29fbf8cb2d2f08e, blob c5e180bd95b484b290450786e309f339777e4657. -/
def historicalInts : List ℤ := [-9759,9607,9521,721,8729,-7633,8213,-183,363,-6974,7280,-465,6912,-6386,-6513,219,6515,-551,6537,-537,-6178,-5404,6162,112,-85,-5045,-451,-671,5651,5088,5223,219,-5052,-4648,-6001,268,5628,-5212,-4656,227,5318,4616,4413,-526,-72,-5027,4350,-495,150,886,-4600,-934,4899,943,-4578,776,-4203,-4517,4299,-47,4174,-3683,-48,-190,-4646,3941,4316,-990,-4405,4932,4397,-730,4274,-4552,764,-416,-4613,3222,3999,519,212,-4397,3691,1006,-4411,-2347,-4145,493,3824,620,-3812,712,-4175,-2212,-3458,-194,4197,-211,-1043,-1543,3329,2990,3503,774,4611,-3340,3083,-809,3094,2572,-4803,-554,3857,3601,-3687,229,3,-2572,-3674,399,-282,-2392,-3335,-77,312,-33,3036,264,-2472,2822,2503,-679,-3311,-3492,1043,911,2904,3202,2760,683,-1803,-2426,-2310,1017,-2853,-3183,506,-20,1872,-1486,1458,410,-434,3586,-1882,1227,2527,-2735,-3288,-1401,-2330,-358,2046,-673,2913,-1687,1442,-723,429,2190,-1005,-647,2751,4095,103,-101,-1731,-3530,2444,-99,2032,2772,-2839,-539,-2617,3505,-1838,-1106,-177,3640,1817,867,2673,-3335,2268,-1102,1354,982,2825,1780,-2560,-2693,-2013,721,-1743,-2760,65,-1316,-2503,-3554,2172,-169,-2341,-1265,-925,950,-1512,-2578,-2415,1582,-1169,4298,589,-138,-566,-3721,1817,732,1799,3450,2510,-422,2485,215,-2643,-1591,-2334,3392,2163,-536,1487,466,-86,-278,-196,3474,-1646,-621,-2288,175,1637,-39,-2120,-2401,2827,544]
theorem historical_length : historicalInts.length = 256 := by decide
def coeffInt (i : Fin 256) : ℤ := historicalInts[i.val]'(by rw [historical_length]; exact i.isLt)
noncomputable def historicalC (i : Fin 256) : ℝ := (coeffInt i:ℝ)/10000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem historical_abs_sum_int : (∑ i : Fin 256, |coeffInt i|) = 625240 := by decide +kernel
theorem historical_abs_sum : (∑ i : Fin 256, |historicalC i|) = (62524:ℝ)/1000 := by
  simp_rw [historicalC,abs_div,abs_of_nonneg (by norm_num : 0≤(10000:ℝ)),← Int.cast_abs]
  rw [← Finset.sum_div, ← Int.cast_sum,historical_abs_sum_int]
  norm_num
theorem historicalC_error : (∑ i : Fin 256, |historicalC i|)^2/10^16 < 4/10^13 := by
  rw [historical_abs_sum]
  norm_num
theorem historical_D256_envelope :
    DN 256 ≤ 1-2*(∑ i, ATK.GramBaezDuarte.b 256 i * historicalC i) +
      ATK.OmegaGramRho.quad (approxG 256) historicalC + 4/10^13 := by
  have h := DN_le_quadratic_envelope historicalC
  linarith [historicalC_error]
#print axioms historical_abs_sum_int
#print axioms historical_abs_sum
#print axioms historicalC_error
#print axioms historical_D256_envelope
end ATK.D256Tail
