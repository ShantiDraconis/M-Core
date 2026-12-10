import ATK.NSCriterio

/-!
# NS-L5 · Identificação da enstrofia do modelo

1. **Proposição.** no modelo genuíno, a enstrofia de uma solução vinda de SolF é 4π²·Q 1 (v(·,t)); a solução maximal existe, é única e a ponte B3 vale.
2. **Enunciado Lean (molde).** os tipos de `ATK.NSCriterio.enstrofia_eq_Q` e `ATK.NSCriterio.criterio` (já existentes).
3. **Parâmetros.** c, T, v com SolF c T v; t ∈ [0,T].
4. **Margem.** igualdade exata.
5. **Alcance.** `ATK.LigacaoNS.modeloNS` (enunciado (A) do Clay, `clayA_iff`).
6. **Evidência.** `ATK.NSCriterio.enstrofia_eq_Q`, `ATK.NSCriterio.criterio` (ponte B3, PROVADA_NO_KERNEL).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NSLocal, NSUnico, NSMaximal, NSPlancherel.
10. **Prova Lean.** `ATK.NSCriterio.enstrofia_eq_Q`, `ATK.NSCriterio.criterio`.
11. **Ligação com o produtor.** reduz O3 no modelo genuíno a uma cota de Q 1 para a solução de Fourier maximal (NS-L6).
-/

set_option autoImplicit false

#check @ATK.NSCriterio.enstrofia_eq_Q
#print axioms ATK.NSCriterio.enstrofia_eq_Q
#check @ATK.NSCriterio.criterio
#print axioms ATK.NSCriterio.criterio
