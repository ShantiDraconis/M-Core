# Linha NS (Clay A): próximos passos terminais

Caminhos relativos a `atk-kernel/`. Nada foi compilado. Nenhum passo abaixo fecha O3.

## 0. Auditoria das definições (`ATK/Conditional/NavierStokes.lean:46-53`, `ATK/LigacaoNS.lean:108-113`)
- `enstrophy` é um `sSup` em ℝ (vale 0 se o conjunto for vazio ou ilimitado). O risco de O3 vacuamente verdadeira
  está afastado: `NSUnico.unicidade` (`NSUnico.lean:1058`) e a solução limitada de `solucaoLocal_compat`
  (`NSCriterio.lean:92`) tornam o conjunto unitário abaixo de T* (`NSCriterio.lean:255-272`, `hens`).
- A premissa `SmoothOn` não é vazia: há existência local (`NSLocal.lean:126,135`) e T* é atingido como `SmoothOn T*`
  (`NSCriterio.lean:250`). Não vi motivo para O3 ser vacuamente falsa (o valor-lixo 0 só facilita a cota).
- `EnstrophyBlowupCriterion` segue trivialmente de `ClayStatementA` (premissa `¬GlobalSmooth` falsa). O enunciado
  é, portanto, mais fraco que o critério de Leray; a prova de B3 usa a solução maximal e tem o conteúdo, mas não o exporta.
- **Assimetria:** no repo há O3 ⇒ Clay(A) (`ProducerPropagation.ns_concrete`), não a recíproca. `SolucaoLocal` exige
  enstrofia finita (`LigacaoNS.lean:98-99`); `SolucaoGlobal` só energia (`:85-90`). Logo ¬O3 não dá ¬Clay(A).
  `ATAQUE.md:46` ("regularidade ⟺ cota a priori") excede o que `AtaqueNS.lean:57` prova (só ⇒).
- `NSPequeno` supõe `y' ≤ −a·y + b·y³` com `a = νλ₁` (toro, Poincaré; `NSPequeno.lean:8-14`). Em ℝ³ não há λ₁ > 0:
  o lema **não se aplica a `modeloNS`**. O texto de progresso de O3 em `obligations.json` sugere o contrário.
- Lacunas "G1–G4": só o rótulo aparece (`mcnf/ESPECIFICACAO_v1.0.0.md:35`, `mcnf/MAPA_EVIDENCIAS_2026-12-08.md:13`).
  Não encontrei a descrição delas neste repo; não as usei.

## Passo 1 (recomendado): regularidade global para dados pequenos no modelo genuíno
Busca: não existe. Há só a EDO abstrata (`NSPequeno.lean:36`) e Galerkin de dimensão finita.
```lean
-- MOLDE NÃO COMPILADO (enunciado como Prop; não é prova)
def DadosPequenosGlobal : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3), (∀ x, div u₀ x = 0) →
    1024 * π ^ 4 * (I₁ + 1) ^ 2 * (Q 0 (v0S u₀) * Q 1 (v0S u₀)) < (4 * π ^ 2 * ν) ^ 4 →
    modeloNS.GlobalSmooth (ν, ⇑u₀)
```
Fonte: Leray 1934 (regularidade com ‖u₀‖₂·‖∇u₀‖₂ pequeno frente a ν²); Fujita–Kato 1964 (versão mais forte, Ḣ^{1/2}).
Conta (c = 4π²ν; conferida à mão), com K² = 2(I₁+1):
1. `L1_sq_le` (`NSEnergia.lean:197`) com r⁴ = Q0/Q2 dá L1² ≤ K²·Q0^{1/4}·Q2^{3/4}.
2. `enstrofia_deriv_le` (`NSContinua.lean:229`) com μ² = Q1/Q2 dá y' ≤ −2c·Q2 + 8π·L1·√(Q1·Q2), y = Q1.
3. Q1² ≤ Q0·Q2 (Cauchy–Schwarz; **lema novo**, não achei no repo) leva a y' ≤ −(2c − 8πK·(Q0·Q1)^{1/4})·Q2.
4. Q0 decresce (`NSContinua.lean:195`); por continuidade/barreira, Q1(t) ≤ Q1(0).
5. `cota_continua` (`:604`) + `explosao_peso4` (`NSMaximal.lean:359`) ⇒ `Tempos` ilimitado;
   depois `solucaoGlobal_compat` (`NSCriterio.lean:198`), como em `criterio` (`:228-246`).
Casos degenerados (Q0 = 0 ou Q2 = 0) precisam de ramo próprio. Estimativa: 150–250 linhas.
Reduz de fato: prova Clay(A), sem hipótese, para uma classe aberta de dados. **Não** reduz O3 em geral:
a pequenez não pode ser removida por esse argumento (cf. `NSExplosao.explosao_comparacao`).

## Passo 2: forma exata do produtor (preenche `producer_equivalence`, hoje null)
```lean
-- MOLDE NÃO COMPILADO
def O3FormaExata : Prop :=
  EnstrophyAPrioriBound modeloNS ↔
    ∀ d, modeloNS.Admissible d → ∀ T : ℝ, 0 < T → modeloNS.SmoothOn d T
```
(⇒): se `Tempos` é limitado, há `SmoothOn T*` com enstrofia ilimitada (`NSCriterio.lean:247-327`), contra O3.
(⇐): aplicar `SmoothOn` em T+1 e usar `unicidade`; a cota vem da definição de `SolucaoLocal` em [0,T].
Dependências: extrair de `criterio` o lema "maximal explode" (refatoração); nenhuma análise nova.
Reduz de fato: **nada** matematicamente (é reformulação). Ganho: fidelidade; O3 = regularidade global na classe de
enstrofia finita. A volta a partir de Clay(A) exigiria mostrar que solução suave de energia finita tem enstrofia
finita localmente em t. Tao 2013 (Anal. PDE 6, Teor. 1.20) dá "H¹ ⇒ Schwartz"; não vi lá a recíproca
(li o artigo só em parte, via resumo automático: https://ar5iv.arxiv.org/html/1108.1165). Não a prometa.

## Passo 3: desigualdade cúbica e taxa de Leray no modelo genuíno
```lean
-- MOLDE NÃO COMPILADO
def AgmonFourier : Prop :=
  ∀ f : E3 → C3, Continuous f → (∀ m, ∃ C, Cota m C f) → L1 f ^ 4 ≤ (16 * π) ^ 2 * (Q 1 f * Q 2 f)
def CubicaGenuina : Prop :=
  ∃ k > 0, ∀ (c T : ℝ) (v : E3 × ℝ → C3), SolF c T v → ∀ t ∈ Set.Icc 0 T,
    ∫ ξ, ‖ξ‖ ^ 2 * (2 * inner ℝ (v (ξ, t)) (dv c v (ξ, t)))
      ≤ k / c ^ 3 * Q 1 (fun ξ => v (ξ, t)) ^ 3
```
Fonte: desigualdade de Agmon; Leray 1934 (taxa ‖∇u(t)‖² ≥ C·ν^{3/2}·(T*−t)^{−1/2}).
Conta: separar |ξ|<r e |ξ|>r (∫ = 4πr e 4π/r), r² = Q2/Q1; depois Young em −2c·Q2 + C·(Q1·Q2)^{3/4}.
Dependências: as duas integrais radiais em ℝ³ (**novas**; `L1_sq_le` usa Q0 e Q2 e daria só y⁴), `enstrofia_deriv_le`,
e `NSExplosao.taxa_leray` (já provado, abstrato) ligado à solução maximal do Passo 2.
Reduz de fato: dá a taxa mínima que um colapso precisa ter (restringe ¬Clay); não reduz O3.

## Ordem e ressalva
Ordem: 1 (único com teorema sem hipótese sobre NS), depois 2 (barato), depois 3.
**Decisão do titular antes de começar:** `mcnf/DECOMPOSICAO_PRODUTORES.md:43-45` registra a regra "proibido formalizar
no ATK o que já é conhecido". Os três passos são formalizações de matemática conhecida.
