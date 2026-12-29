import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi254 : (add (prefixRow Adata Bdata 254) (tailRow Adata Bdata 254)).hi = 441253869463993498363031343982 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
