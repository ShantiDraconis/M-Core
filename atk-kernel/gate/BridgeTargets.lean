import ATK.Termos
import ATK.MordellWeilGeral
import ATK.NSCriterio

/-!
# Bridge targets at the current pin (no GRH needed)

Compilation fails if any type below differs from the LacunasQ field it claims to fill.

* Mordell–Weil bridge, own proof (`PROVA_PRÓPRIA`): field `mordellWeil`. Does not close BSD.
* NS bridge B3, own proof (`PROVA_PRÓPRIA`): field `nsB3`. Does not close NS (`nsO3` stays open).
-/

example : ATK.LigacaoBSD.MordellWeil := ATK.MordellWeilGeral.mordellWeil

example : ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS := ATK.NSCriterio.criterio

#print axioms ATK.MordellWeilGeral.mordellWeil
#print axioms ATK.NSCriterio.criterio
