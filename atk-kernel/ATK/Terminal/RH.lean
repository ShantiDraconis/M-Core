import ATK.FinalRoot
import ATK.NecessidadeRH
import Main

/-!
# Portão terminal de RH

Instancia o modelo `terminal-templates/RH.lean.tpl` com a prova externa
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (Lean v4.35.0, Mathlib `56a00585`),
cujo módulo `Main` prova `riemannHypothesis : RiemannHypothesis` no namespace raiz, com o
`RiemannHypothesis` da própria Mathlib.

* `produtor`: `D_N → 0` (O1m), pela direção da necessidade de `ATK.NecessidadeRH.rh_iff_DN`.
* `terminal`: o enunciado oficial, pela direção da suficiência (B1, Báez-Duarte).

O caminho RH → `D_N → 0` → RH não acrescenta matemática: serve para o portão ter a forma
registrada em `scripts/terminal_gates.json` (produtor `D_N → 0`, equivalência `rh_iff_DN`).
Classe: consequência.

Instalação: `python3 scripts/instalar_portao.py RH`. O instalador compila, confere
`#print axioms` ⊆ {propext, Classical.choice, Quot.sound} e o tipo elaborado; só então
acrescenta o `import` em `ATK.lean` e os teoremas em `scripts/expected_theorems.txt`.
Este arquivo NÃO altera `OPEN_MATH`/`CLOSED_MATH`: isso é recalculado pelo CI.
-/

namespace ATK.Terminal.RH

theorem produtor : Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) :=
  ATK.NecessidadeRH.rh_iff_DN.mp _root_.riemannHypothesis

theorem terminal : RiemannHypothesis := ATK.NecessidadeRH.rh_iff_DN.mpr produtor

/-- Direct producer required by ATK.FinalRoot.Produtores. -/
theorem produtor_vazio : IsEmpty ATK.ForaDaLinha.ZeroFora :=
  ATK.ForaDaLinha.riemann_iff_vazio.mp _root_.riemannHypothesis

/-- Recover the same producer through the historical DN route. -/
theorem produtor_vazio_via_DN : IsEmpty ATK.ForaDaLinha.ZeroFora :=
  ATK.ForaDaLinha.riemann_iff_vazio.mp terminal

end ATK.Terminal.RH

#print axioms ATK.Terminal.RH.produtorQ
#print axioms ATK.Terminal.RH.terminal

#print axioms ATK.Terminal.RH.produtor_vazio
#print axioms ATK.Terminal.RH.produtor_vazio_via_DN
