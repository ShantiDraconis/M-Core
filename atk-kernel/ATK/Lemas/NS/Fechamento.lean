import ATK.Lemas.NS.CotaGrande
import ATK.NSCriterio

/-!
# NS-L7 · Fechamento com clayA_iff

1. **Proposição.** NS-L6 implica o enunciado (A) do Clay no modelo genuíno.
2. **Enunciado Lean (molde).** `ATK.Lemas.NS.Fechamento : Prop := CotaAPriori → ClayStatementA modeloNS`.
3. **Parâmetros.** nenhum.
4. **Margem.** qualitativa.
5. **Alcance.** `modeloNS`; pelo `ATK.LigacaoNS.clayA_iff`, `ClayStatementA modeloNS` é o texto (A) do Clay.
6. **Evidência.** `ATK.Conditional.NavierStokes.ns_conditional` com a ponte B3 (`ATK.NSCriterio.criterio`).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NS-L5 (B3), NS-L6 (como hipótese).
10. **Prova Lean.** `ATK.Lemas.NS.fechamento`.
11. **Ligação com o produtor.** isola NS-L6, mas é **provável reformulação**: a recíproca (enunciado (A) ⇒ CotaAPriori, por unicidade e continuidade da enstrofia em [0, T]) não está formalizada; o juízo marca `recíproca não provada`.
-/

set_option autoImplicit false

namespace ATK.Lemas.NS

/-- **Molde NS-L7.** -/
def Fechamento : Prop :=
  CotaAPriori → ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS

theorem fechamento : Fechamento := fun h =>
  ATK.Conditional.NavierStokes.ns_conditional ATK.NSCriterio.criterio h

end ATK.Lemas.NS

#check @ATK.LigacaoNS.clayA_iff
#print axioms ATK.Lemas.NS.fechamento
