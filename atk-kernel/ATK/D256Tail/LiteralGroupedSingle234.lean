import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi234 : (add (prefixRow Adata Bdata 234) (tailRow Adata Bdata 234)).hi = -51194955731394080942413618989 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
