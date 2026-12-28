import ATK.ZeroClasses.LittlewoodMu
import ATK.DInfinito

/-!
Separado de `ATK.DInfinito` (commit 44be1b50) para desfazer o ciclo de imports.
O teorema `ATK.DInfinito.rh_iff_dInf_eq_zero_proved` passou a ser declarado em
`ATK.ZeroClasses.LittlewoodMu` (bd6b30c4); aqui só se reexporta, sem segunda declaração
(a duplicata quebrava `lake build ATKExtra` no pino em 27/12).
-/

#print axioms ATK.DInfinito.rh_iff_dInf_eq_zero_proved
