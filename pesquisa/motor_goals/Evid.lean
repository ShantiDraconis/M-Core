import ATK.BaezDuarteBridge
import ATK.CookLevinNP
import ATK.BLProva
open ATK
theorem evid_B1 : ATK.Conditional.Riemann.BaezDuarteCriterion := ATK.BaezDuarteBridge.baezDuarteCriterion
theorem evid_B4 : ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT := ATK.CookLevinNP.cookLevin
theorem evid_B9 : ATK.BohrLandau.TeoremaBohrLandau := ATK.BLProva.bohrLandau
#print axioms evid_B1
#print axioms evid_B4
#print axioms evid_B9
