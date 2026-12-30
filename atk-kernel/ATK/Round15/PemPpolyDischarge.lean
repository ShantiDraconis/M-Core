import ATK.PemPpoly

namespace ATK.Round15

/-- Exact producer for worklist row 1092; no separation claim. -/
theorem row1092_exact : ATK.AtaquePvsNP.PemPpoly :=
  ATK.PemPpoly.pemPpoly

/-- Original consumer with its P ⊆ P/poly premise discharged. -/
theorem p_ne_np_de_ppoly_reduced
    (hN : ATK.AtaquePvsNP.NPnaoEmPpoly) :
    ATK.LigacaoPNP.PneNPQ :=
  ATK.AtaquePvsNP.p_ne_np_de_ppoly row1092_exact hN

#print axioms row1092_exact
#print axioms p_ne_np_de_ppoly_reduced

end ATK.Round15
