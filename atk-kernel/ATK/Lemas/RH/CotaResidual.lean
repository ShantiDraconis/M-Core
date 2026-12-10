import ATK.Conditional.Riemann

/-!
# RH-L1 · Cota do resíduo de Báez-Duarte

1. **Proposição.** para todo ε > 0 existem N e coeficientes c : Fin N → ℝ com residualSq N c < ε.
2. **Enunciado Lean (molde).** `ATK.Lemas.RH.CotaResidual : Prop` (abaixo).
3. **Parâmetros.** ε : ℝ, ε > 0 (quantificado); N : ℕ e c : Fin N → ℝ (existenciais). Nenhum parâmetro livre.
4. **Margem.** numérica, não prova: D_1500 = 0,006244… (45 dígitos, `numerics/dn_N1500_prec45.csv`), e D_N é atingido por um c (`GramBaezDuarte.DN_attained`); logo vale para ε > D_1500.
5. **Alcance.** a distância de Báez-Duarte literal (`ATK.Conditional.Riemann.residualSq`, indicadora de (0,1] contra ρ_k(t) = {1/(kt)} em L²(0,∞)).
6. **Evidência.** equivalente a RH no kernel (`cotaResidual_iff_rh`, RH-R1); domínio: integrando integrável (`BaezDuarteBridge.integrable_res_sq`), sem valor-lixo da integral de Bochner; quantificadores: a ordem com ε fixo é falsa (`ordem_trocada_falsa`, RH-Q1). Pela rota própria do ATK: nenhuma prova. Pela prova externa: `RH-L1x` (`CotaResidualExterna.lean`).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** rota própria: o lema é equivalente a RH; aproximar a indicadora por combinações finitas de ρ_k para todo ε exige controle dos zeros de ζ (Báez-Duarte). Cálculo até N = 1500 não estabelece o quantificador em ε.
9. **Dependências.** nenhuma (é o núcleo).
10. **Prova Lean.** nenhuma neste arquivo; `ATK.Lemas.RH.cotaResidual_externa` em `CotaResidualExterna.lean` (exige a dependência GRH).
11. **Ligação com o produtor.** RH-L1 + RH-L2 (limite) dão o produtor O1m `D_N → 0`; com RH-L3 (transferência) dão RH (RH-L4).
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

/-- **Molde RH-L1.** Para todo `ε > 0`, algum resíduo de Báez-Duarte fica abaixo de `ε`. -/
def CotaResidual : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ c : Fin N → ℝ, ATK.Conditional.Riemann.residualSq N c < ε

end ATK.Lemas.RH
