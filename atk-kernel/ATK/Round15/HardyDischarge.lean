import ATK.ZeroClasses.HardyTeorema

namespace ATK.Round15

/-- Exact producer for worklist row 804. -/
theorem row804_exact : ATK.AtaqueRH.TrocasInfinitas :=
  ATK.ZeroClasses.Hardy.trocasInfinitas

/-- Original consumer with its sign-change premise discharged. -/
theorem hardy_of_trocas_closed : ATK.AtaqueRH.Hardy :=
  ATK.AtaqueRH.hardy_of_trocas row804_exact

#print axioms row804_exact
#print axioms hardy_of_trocas_closed

end ATK.Round15
