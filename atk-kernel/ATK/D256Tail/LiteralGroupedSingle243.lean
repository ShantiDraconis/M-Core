import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi243 : (add (prefixRow Adata Bdata 243) (tailRow Adata Bdata 243)).hi = 13352713766922454316802815823 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
