# Linha RH: próximo passo terminável = fechar B10 (`ATK.BohrLandau.CrescimentoN`)

Nada aqui foi compilado (não há Lean na máquina). **Nenhum passo toca O1m**: D_N → 0 é RH (`rh_iff_DN`) e não conheço
lema terminável que a reduza. B10 não está entre as pontes do portão RH (`terminal_gates.json`: só B1).
Ganho: `Densidade` incondicional (`BLProva.lean:366`) e a hipótese de `ZeroIncognito.lean:192` descarregada.

## Achado
`RiemannVonMangoldt.lean:27` registra que B10 (zeros *distintos*) não segue de RvM sem cota de multiplicidade
melhor que O(log T). Isso vale para a rota por máximo; basta uma cota **em média**:
∫_U^{2U} |N(t) − m(t)| dt = o(U log U). Ela sai de Jensen + média quadrática, com peças que o repositório já tem.

## Já existe (não refazer)
- `FechamentoO1.lean:112` N (com multiplicidade); `:81` zerosAte (mesmo conjunto que `BohrLandau.lean:45` todos).
- `ZeroClasses/RiemannVonMangoldt.lean:523` riemannVonMangoldt; `:363` formula_N; `:396` im_E_meio; `:420` m; `:89` NaoOrdenada.
- `ZeroClasses/VariacaoArg.lean:218` variacao (k zeros de Re ζ ⇒ |Im ∫| ≤ (k+1)π); `:287` gT; `:299` gT_analitica; `:382` conta_zeros_re.
- `BLJensen.lean:23` sum_divisor_mul_log_le; `:77` ncard_le_sum_divisor.
- `BLEulerMaclaurin.lean:88` zeta_eq (Re s>0); `BLCauda.lean:153` cauda_L2 (σ>0).
- `BLDirichlet.lean:96,184,203,276` integral_D_sq_le, offdiag_le, sum_sym, sum_k_le (valem para todo σ).
- `BLMediaZeta.lean:48` bloco e `BLDirichlet.lean:343` media_D exigem σ>1/2: não bastam, daí o passo 1.

## Passo 1: média quadrática até σ = 1/4  [molde, NÃO COMPILADO]
```lean
def MediaCritica : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ σ U : ℝ, 1/4 ≤ σ → σ ≤ 4 → 4 ≤ U →
  ∫ t in U..2*U, ‖riemannZeta (σ + t*I)‖^2 ≤ C * U^(1 + 2 * max (1/2 - σ) 0) * (1 + Real.log U)^2
```
Prova no papel: N=⌊U⌋ em zeta_eq. Polinômio: (U + O(N log N))·Σ_{n≤N} n^{-2σ}, com Σ ≤ N^{2max(1/2−σ,0)}(1+log N).
Cauda: |s|²·π N^{-2σ}/σ = O(U^{2−2σ}). Termo N^{1−s}/(s−1): O(U^{1−2σ}).
Fonte: Titchmarsh, cap. VII (valores médios). Reduz: nada de O1m; é ferramenta.

## Passo 2: S(t) é o(log t) em média  [molde, NÃO COMPILADO]
```lean
def MediaS : Prop := Tendsto (fun U : ℝ =>
  (∫ t in U..2*U, |(ATK.FechamentoO1.N t : ℝ) - ATK.ZeroClasses.RvM.m t|) / (U * Real.log U)) atTop (𝓝 0)
-- alvo: theorem mediaS_de_media (h : MediaCritica) : MediaS
```
Prova no papel. Fixe η∈(0,1/4], r=3/2, R=r+η. Para t não ordenada, formula_N + variacao + Jensen em gT t dão
|N−m|(t) ≤ média_círculo(log‖gT t‖)/log(R/r) + C (C usa ‖gT t 2‖ ≥ 2−π²/6).
Em z=2+Re^{iθ}, σ=Re z∈[1/4,4], d(σ)=max(1/2−σ,0), M=K·U^{d}(1+log U): aplique o lema A com x=‖gT t z‖,
integre em t∈[U,2U] (Fubini no majorante contínuo) e use o passo 1 (|‖gT‖²| ≤ média dos dois |ζ|²):
∫ média_círculo ≤ U·(média(d)·log U + log(1+log U) + C').
Os argumentos t±R·sen θ saem de [U,2U] em até 2: aplique o passo 1 em U/2, U e 2U (U≥8).
Só há d>0 num arco |θ−π| ≤ π√(η/3), com d≤η, logo média(d) ≤ η^{3/2}. E log(R/r) ≥ η/2.
Portanto limsup ∫|N−m| / (U log U) ≤ 2√η. Como η é arbitrário, o limite é 0. (Ordenadas têm medida nula.)
Fonte: Backlund 1918 / Titchmarsh §9.4 (arg por Jensen). A versão em média é dedução minha, sem referência
textual; é muito mais fraca que o 2º momento de S(t) de Selberg (1946), que a implica. Não é resultado novo.
Cuidado em Lean: log 0 = 0 e integrabilidade de log‖gT‖ (usar circleAverage_mono contra o majorante).

## Passo 3: MediaS ⇒ B10  [molde, NÃO COMPILADO]
```lean
-- alvo: theorem crescimentoN_de_mediaS (h : MediaS) : ATK.BohrLandau.CrescimentoN
```
Prova no papel. Fixe ε>0, h=επ/4. "Grande": zero em (U,2U] com ordem > ε log U. Corte em células I=(a,a+h].
Se I tem um grande e Z é o total (com ordem) de zeros grandes em I, então para t∈(a−h,a]: N(t+2h)−N(t) ≥ Z.
Como m(t+2h)−m(t) ≤ ε log U/4 + O(1), vem Z ≤ 2(|E t|+|E(t+2h)|), E=N−m, para U grande.
Integrando e somando: Σ_grandes ≤ (4/h)∫_{U−h}^{2U+3h}|E| = o(U log U).
RvM: N(2U)−N(U) = (U log U)/2π + O(U). Pelo lema B, nº de distintos ≥ (1+o(1))·U/(2πε).
Logo todos(2U).ncard/U → ∞. Fonte da conclusão: Selberg 1942 (proporção positiva na reta, Titchmarsh cap. X)
implica N_distintos ≫ T log T; aqui só se obtém N_distintos/T → ∞, que é o que B10 pede.
Reduz: B10 fica provada se 1–3 compilarem. Não é necessária nem suficiente para O1m.

## Lemas pequenos com prova completa (sem sorry, NÃO COMPILADOS)
```lean
import Mathlib

/-- Lema A: reta tangente do log, válida também em x = 0 (convenção log 0 = 0). -/
theorem log_le_tangente {x M : ℝ} (hx : 0 ≤ x) (hM : 2 ≤ M) :
    Real.log x ≤ Real.log M + ((x / M) ^ 2 - 1) / 2 := by
  have hM0 : 0 < M := by linarith
  rcases hx.eq_or_lt with h | h
  · have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM
    have h3 := Real.log_two_gt_d9
    have e : (((0 : ℝ) / M) ^ 2 - 1) / 2 = -(1 / 2) := by rw [zero_div]; norm_num
    rw [← h, Real.log_zero, e]
    norm_num at h3
    linarith
  · have hq : 0 < (x / M) ^ 2 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hq
    rw [Real.log_pow, Real.log_div h.ne' hM0.ne'] at h1
    push_cast at h1
    linarith

/-- Lema B: massa total ≤ K·(nº de pontos) + massa dos pontos de peso > K. -/
theorem soma_le_card_add_grandes {α : Type*} (s : Finset α) (w : α → ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∑ x ∈ s, (w x : ℝ) ≤ K * s.card + ∑ x ∈ s.filter (fun x => K < (w x : ℝ)), (w x : ℝ) := by
  have e : K * (s.card : ℝ) = ∑ _x ∈ s, K := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_filter, e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · linarith
  · have h' := not_lt.mp h
    linarith
```

## Ordem sugerida e limites
Passo 3 primeiro (combinatório, só depende de RvM já listado em expected_theorems.txt:7471), depois 1, depois 2.
Riscos: o argumento é revisão minha apenas, sem checagem independente nem kernel; B10 segue
PUBLICADA_NAO_FORMALIZADA até compilar com os axiomas padrão. Não rodei nem avaliei fecha_rh.sh / grh-lean.
