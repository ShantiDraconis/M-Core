import ATK.DInfinito
import ATK.ZeroClasses.LittlewoodMu

/-!
# `RH ↔ dInf = 0` com a necessidade já provada

Separado de `ATK.DInfinito` para não criar ciclo de imports: `ATK.ZeroClasses.LittlewoodMu` alcança
`ATK.DInfinito` pela cadeia `ZeroClasses.Zeta → XiMomentos → … → CaudaMeio → ZetaTroca → DInfinito`, e o
import direto de `LittlewoodMu` dentro de `DInfinito` fechava o ciclo. O teorema mantém o mesmo nome.
-/

-- O teorema `ATK.DInfinito.rh_iff_dInf_eq_zero_proved` passou a ser declarado em
-- `ATK.ZeroClasses.LittlewoodMu` (mesmo nome e enunciado); este módulo só o reexpõe pelo import.

#print axioms ATK.DInfinito.rh_iff_dInf_eq_zero_proved
