/-
  Raiz OPCIONAL dos módulos que importam a prova externa de RH (`import Main`, lsernau/grh-lean).
  Fora de qualquer rota de fechamento (decisão de 21/12/2026: prova externa não fecha linha).
  Saiu de ATK.lean: o build padrão não compila mais a GRH (que pede cerca de 24 GB).
  Para compilar só se pedido: `lake build ATKExterno`.
-/
import ATK.Terminal.RH
import ATK.HerancaRH
import ATK.Lemas.RH.CotaResidualExterna
import ATK.Cert.RecoveredRootFields
import ATK.Oraculo.HerancaFolhas20261230
