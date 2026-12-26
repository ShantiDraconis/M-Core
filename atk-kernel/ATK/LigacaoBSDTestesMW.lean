import ATK.LigacaoBSDTestes
import ATK.MordellWeilGeral

/-!
# Forma de Taylor de BSD com Mordell–Weil provado

Separado de `ATK.LigacaoBSDTestes` para não criar ciclo de imports: `ATK.MordellWeilGeral` importa
`ATK.BSDInvariantes → ATK.L4Base → ATK.LigacaoBSDTestes`, e o import de `MordellWeilGeral` dentro de
`LigacaoBSDTestes` fechava o ciclo. Os teoremas mantêm os mesmos nomes.
-/

namespace ATK.LigacaoBSDTestes

/-- Taylor form with the proved Mordell–Weil parameter supplied directly. -/
theorem taylor_of_clay_proved : ATK.LigacaoBSD.ClayBSD → ATK.LigacaoBSDTestes.ClayBSDTaylor :=
  ATK.LigacaoBSDTestes.taylor_of_clay ATK.MordellWeilGeral.mordellWeil

/-- Exact equivalence without a Mordell–Weil hypothesis. -/
theorem taylor_iff_proved : ATK.LigacaoBSDTestes.ClayBSDTaylor ↔ ATK.LigacaoBSD.ClayBSD :=
  ⟨ATK.LigacaoBSDTestes.clay_of_taylor, taylor_of_clay_proved⟩

end ATK.LigacaoBSDTestes

#print axioms ATK.LigacaoBSDTestes.taylor_of_clay_proved
#print axioms ATK.LigacaoBSDTestes.taylor_iff_proved
