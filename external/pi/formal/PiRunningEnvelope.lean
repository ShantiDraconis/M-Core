import Mathlib
namespace PiRunningEnvelope
def envelope (xs : List ℕ) : ℕ := xs.foldl max 0
theorem extend_bound (g s c : ℕ) (hg : g ≤ c) (hs : s ≤ c) : max g s ≤ c := max_le hg hs
theorem monotone_bound (g c d : ℕ) (hg : g ≤ c) (hcd : c ≤ d) : g ≤ d := hg.trans hcd
theorem last_witness : (4 : ℤ)*43066^2 ≤ 49*180551680 := by norm_num
theorem last_slack : (49 : ℤ)*180551680-4*43066^2 = 1428310896 := by norm_num
end PiRunningEnvelope
