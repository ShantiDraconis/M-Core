import ATK.Termos
import ATK.Terminal.RH
import ATK.MordellWeilGeral
import ATK.NSCriterio

/-!
# Minimal targets at the current pin

Compilation fails if any type below differs from the LacunasQ field it claims to fill.

* O1, imported proof (`PROVA_EXTERNA`): `riemannHypothesis` from lsernau/grh-lean proves Mathlib's
  `RiemannHypothesis`; `ATK.Terminal.RH.produtor_vazio` has the type of the field `rh`.
* Mordell–Weil bridge, own proof (`PROVA_PRÓPRIA`): `ATK.MordellWeilGeral.mordellWeil` has the type
  of the field `mordellWeil`.
* NS bridge B3, own proof (`PROVA_PRÓPRIA`): `ATK.NSCriterio.criterio` has the type of the field
  `nsB3` (enstrophy blow-up criterion in the genuine model `modeloNS`).

None closes more than its field: an imported RH is not an independent proof of RH, Mordell–Weil
does not close BSD, and B3 does not close NS (the a priori bound `nsO3` stays open).
-/

example : RiemannHypothesis := riemannHypothesis

example : ATK.Termos.RH.produtorQ := ATK.Terminal.RH.produtor_vazio

example : ATK.LigacaoBSD.MordellWeil := ATK.MordellWeilGeral.mordellWeil

example : ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS := ATK.NSCriterio.criterio

#print axioms riemannHypothesis
#print axioms ATK.Terminal.RH.produtor_vazio
#print axioms ATK.MordellWeilGeral.mordellWeil
#print axioms ATK.NSCriterio.criterio
