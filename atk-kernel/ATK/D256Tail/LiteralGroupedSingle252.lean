import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi252 : (add (prefixRow Adata Bdata 252) (tailRow Adata Bdata 252)).hi = 9809092637514641104265065452 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
