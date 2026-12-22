import ATK.ClosedMathReal
import ATK.BSDRankUnconditionalBridge

namespace ATK.Closure.ResidualEquivalences

/-- Exact reduction of three terminal obligations, not a proof of their truth. -/
theorem three_exact : type_of% ATK.ClosedMathReal.tres_lacunas_iff := ATK.ClosedMathReal.tres_lacunas_iff

/-- The two BSD rank branches are jointly equivalent to the classical rank target. -/
theorem bsd_rank_exact : type_of% ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07 := ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07

/-- The full BSD model is equivalent to the full classical target. -/
theorem bsd_full_exact : type_of% ATK.BSDRankUnconditionalBridge.full_iff_clay_full := ATK.BSDRankUnconditionalBridge.full_iff_clay_full

end ATK.Closure.ResidualEquivalences

#print axioms ATK.Closure.ResidualEquivalences.three_exact
#print axioms ATK.Closure.ResidualEquivalences.bsd_rank_exact
#print axioms ATK.Closure.ResidualEquivalences.bsd_full_exact
