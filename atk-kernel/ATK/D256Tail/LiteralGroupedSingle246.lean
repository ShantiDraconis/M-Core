import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi246 : (add (prefixRow Adata Bdata 246) (tailRow Adata Bdata 246)).hi = -810889867719479528239295177904 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
