import ATK.Termos
import ATK.BSDContinuationBound
import ATK.GeneratingLaws.LEP
import ATK.GeneratingLaws.LCDU
import ATK.GeneratingLaws.LEXP
import ATK.GeneratingLaws.LRAC
import ATK.GeneratingLaws.LDAR
import ATK.GeneratingLaws.LCA
import ATK.GeneratingLaws.LCPB
import ATK.GeneratingLaws.LCPS
import ATK.GeneratingLaws.LIAA
import ATK.GeneratingLaws.LRQ
import ATK.GeneratingLaws.LELE
namespace ATK.GeneratingLaws
theorem modularity_from_LIAA (h : LIAA) : LCA := ATK.BSDContinuationBound.modularidade_of_refined h
end ATK.GeneratingLaws
