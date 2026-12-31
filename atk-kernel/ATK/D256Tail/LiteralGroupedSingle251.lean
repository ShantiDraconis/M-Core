import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi251 : (add (prefixRow Adata Bdata 251) (tailRow Adata Bdata 251)).hi = -210664156056358088155120873148 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
