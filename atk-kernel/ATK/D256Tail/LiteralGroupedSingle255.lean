import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi255 : (add (prefixRow Adata Bdata 255) (tailRow Adata Bdata 255)).hi = -449348001532561632216335658099 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
