import ATK.Conditional.NavierStokes
import ATK.LigacaoNS

/-!
# NS-L6 · Cota a priori para dado grande (núcleo)

1. **Proposição.** para todo dado admissível e todo T > 0 com solução suave em [0,T), a enstrofia é limitada em [0,T).
2. **Enunciado Lean (molde).** `ATK.Lemas.NS.CotaAPriori : Prop := EnstrophyAPrioriBoundQ modeloNS` (abaixo).
3. **Parâmetros.** u₀ = (ν, campo) admissível (ν > 0, Schwartz, divergência nula); T > 0; B existencial.
4. **Margem.** nenhuma conhecida para dado grande.
5. **Alcance.** modelo genuíno `modeloNS`. Domínio não vazio: `LigacaoNS.zero_admissivel`, `LigacaoNS.zero_global`. Valor-lixo: `enstrophy` é um `sSup`, que vale 0 para conjunto vazio ou ilimitado; o caso singleton (unicidade) só está provado dentro de `NSCriterio.criterio` (`have hens`), não exportado — pendência de domínio.
6. **Evidência.** nenhuma prova. NS-L1 a NS-L3 dão y′ ≤ −a·y + b·y³ e ∫ y ≤ E₀/(2ν); NS-L4 fecha só com b·M² < a.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** supercrítico: a desigualdade cúbica com energia integrável admite explosão do tipo y ~ (T − t)^(−1/2), que tem integral finita; a rota S ≤ θνz + C·y² foi refutada no próprio projeto. Falta uma quantidade controlada além da energia.
9. **Dependências.** NS-L1, NS-L2, NS-L3, NS-L5.
10. **Prova Lean.** nenhuma.
11. **Ligação com o produtor.** é o produtor O3 (`produtorO3 modeloNS`); com NS-L7 dá o enunciado (A) do Clay.
-/

set_option autoImplicit false

namespace ATK.Lemas.NS

/-- **Molde NS-L6** (núcleo aberto): a cota a priori da enstrofia no modelo genuíno. -/
def CotaAPriori : Prop :=
  ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS

end ATK.Lemas.NS
