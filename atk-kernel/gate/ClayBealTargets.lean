import ATK.FinalRootClayBeal

/-! Targets for the second closure specification FINAL_ROOT_CLAY_BEAL (spec only; no obligation filled). -/

example (C : ATK.HodgeOficial.ConstrucoesHodge) :
    ATK.FinalRootClayBeal.FINAL_ROOT_CLAY_BEAL C ↔
      (ATK.EnunciadosOficiais.RH ∧ ATK.EnunciadosOficiais.Beal ∧ ATK.EnunciadosOficiais.NS ∧
        ATK.EnunciadosOficiais.PNP ∧ ATK.LigacaoBSD.ClayBSD ∧ ATK.EnunciadosOficiais.Hodge C ∧
        ATK.YMOficial.YMNucleo) :=
  Iff.rfl

#print axioms ATK.FinalRootClayBeal.fecha
#print axioms ATK.FinalRootClayBeal.de_sete
