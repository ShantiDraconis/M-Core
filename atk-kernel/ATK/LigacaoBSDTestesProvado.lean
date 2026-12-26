import ATK.MordellWeilGeral
import ATK.LigacaoBSDTestes

/-!
Separado de `ATK.LigacaoBSDTestes` (commit 73e5b4a9) para desfazer o ciclo de imports
LigacaoBSDTestes → MordellWeilGeral → BSDInvariantes → L4Base → LigacaoBSDTestes; os nomes não mudam.
-/

open Filter Topology ATK.LigacaoBSD

namespace ATK.LigacaoBSDTestes

/-- Taylor form with the proved Mordell–Weil parameter supplied directly. -/
theorem taylor_of_clay_proved : ClayBSD → ClayBSDTaylor :=
  taylor_of_clay ATK.MordellWeilGeral.mordellWeil

/-- Exact equivalence without a Mordell–Weil hypothesis. -/
theorem taylor_iff_proved : ClayBSDTaylor ↔ ClayBSD :=
  ⟨clay_of_taylor, taylor_of_clay_proved⟩

end ATK.LigacaoBSDTestes

#print axioms ATK.LigacaoBSDTestes.taylor_of_clay_proved
#print axioms ATK.LigacaoBSDTestes.taylor_iff_proved
