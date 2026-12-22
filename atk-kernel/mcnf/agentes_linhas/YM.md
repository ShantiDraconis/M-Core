# Yang–Mills: L5, B7, O8 (leitura de fonte; nada compilado)

Caminhos relativos a `atk-kernel/`. Nenhum item abaixo fecha L5, B7 ou O8.

## 1. O que já existe (não refazer)
- RP ⇒ Hilbert: FEITO. `ATK/OSTransferencia.lean:115` (`DadosOS`), `:185` (`Hil`), `:227` (`norm_S_le`), `:274` (`P(t)`), `:323` (`lacuna_OS`).
- Medida estacionária + RP ⇒ dados OS ⇒ lacuna: `ATK/OSProcesso.lean:32`, `lacuna_processo`, `vacuo_unico_processo`; simetrias: `ATK/OSSimetria.lean:30`.
- Instâncias: só `DadosOS` em ℂ² (`ATK/OSExemplo.lean:40`). Não achei NENHUM habitante de `ProcessoOS`.
- Calibre e Wilson: `ATK/BaseRedeCalibre.lean`, `ATK/BaseWilsonMedida.lean`. RP abstrata: `ATK/BasePositividadeReflexao.lean`; `ATK/AtaqueYM.lean:29` (`FormaRefletida`), `:36` (`rp_de_forma`).
- Campo livre de Wightman/Fock: não achei. Wilson refletida (F5.3, Y3'): aberta (`ATAQUE.md:93`).

## 2. `YMClay Corresponde`: há escolhas que trivializam?
Definições: `ATK/YMOficial.lean:144` (`YMNucleo`), `:151` (`YMClay`); `ATK/EnunciadosOficiais.lean:45` (`Correspondencia`).
- SIM, para baixo até o núcleo: `Corr := True` dá `YMClay ↔ YMNucleo` (`nucleo_sem_g`, `:167`). Nunca fica mais fraco que `YMNucleo` (`clay_implica_nucleo`, `:158`).
- SIM, para falso: `Corr := False` torna `YMClay` falso se existir 𝔤 compacta simples. Logo `YM Corr` com `Corr` livre não é um enunciado determinado.
- `YMNucleo` não usa 𝔤 na teoria. `../conditional/F1_O8.md` argumenta POR FONTE que `:φ²:` do campo livre massivo o satisfaz; não está no kernel.
- NÃO há no repositório testemunha de `CompactaSimples`. Sem ela, o kernel não exclui que `YMNucleo` seja vácuo (verdadeiro por falta de 𝔤). Matematicamente su(2) serve; falta provar (passo 1).
- Inferência minha, não verificada: um `Corr` que só enxergue `dim 𝔤` ainda seria satisfeito por `:Σₐ φₐ²:` (dim 𝔤 cópias livres). `Corr` útil precisa exigir interação ou o colchete de 𝔤.

### Mais grave: o portão terminal de YM
- `scripts/terminal_gates.json` (linha YM) pede `ClayYM modeloGenuino`, paramétrico (`ATK/Conditional/YangMills.lean`), e NÃO `YMClay`/`YMNucleo`.
- `terminal-templates/YMModelo.lean.tpl` aceita qualquer `YMModel`. Com `ATK/F1YM.lean:24` (`modeloVacuo`), ponte e produtor são triviais (`:40`).
- A refutação também sai de graça com um modelo `CompactSimple := True`, `IsQuantumYM := False`.
- A única barreira é o status manual L5 = `CLOSED` (`scripts/universal_green.py:154`; `scripts/instalar_portao.py:105`).
- Recomendação (decisão do titular, não é prova): proibir L5 `CLOSED` enquanto `modeloGenuino` não for construído sobre `Wightman` com `Corr` fixo.

## 3. Passos terminais (moldes NÃO COMPILADOS; só enunciados, provas a escrever)

### Passo 1 (prioridade): não vacuidade e alcance exato de `Corr`
```lean
-- usar tipo sinônimo de Fin 3 → ℝ: evita o colchete pontual (abeliano) de Pi
theorem existe_compacta_simples :
    ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤), ATK.YMOficial.CompactaSimples 𝔤

theorem corr_falsa : ¬ ATK.YMOficial.YMClay (fun _ _ _ _ _ _ _ _ => False)

theorem nucleo_iff_uma_teoria : ATK.YMOficial.YMNucleo ↔
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (W : ATK.L5Base.Wightman H),
      ATK.YMOficial.NaoTrivial W ∧ ∃ Δ : ℝ, 0 < Δ ∧ ATK.YMOficial.GapMassa W Δ
```
- Fonte: (ℝ³, ×) ≅ su(2); `ad_x² v = (x·v)x − |x|² v`, logo `K(x,x) = −2|x|²`; um ideal não nulo gera tudo.
- Dependências: `Mathlib.LinearAlgebra.CrossProduct` (`Cross.lieRing`, nome a conferir), `LieAlgebra.IsSimple`, `LieModule.traceForm`.
- Reduz: elimina a vacuidade por 𝔤 e passa para o kernel "𝔤 é decorativo em O8". Não prova O8.
- Tamanho estimado: pequeno (um arquivo, menos de 150 linhas).

### Passo 2: primeiro habitante de `ProcessoOS`, com lacuna m (setor de uma partícula)
```lean
-- X = ℝ × Real.Angle ; μ = Cauchy(m) ⊗ Haar normalizada
-- τ t (ω,u) = (ω, u + ↑(ω*t)) ; θ (ω,u) = (−ω, u) ; φ t (ω,u) = √2 · cos(u + ↑(ω*t))
-- A = span ℂ ({1} ∪ {φ t | 0 ≤ t})
noncomputable def processoMassivo (m : ℝ) (hm : 0 < m) :
    ATK.OSProcesso.ProcessoOS (ℝ × Real.Angle)

theorem covariancia (m : ℝ) (hm : 0 < m) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (processoMassivo m hm).B (φc s) (φc t) = (Real.exp (-(m * (s + t))) : ℂ)
-- φc t : ℝ × Real.Angle → ℂ é a coerção de φ t
theorem lacuna_massiva (m : ℝ) (hm : 0 < m) (w : (processoMassivo m hm).dados.Hil)
    (hw : ⟪(processoMassivo m hm).dados.ι (processoMassivo m hm).dados.Ω, w⟫_ℂ = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖(processoMassivo m hm).dados.P t w‖ ≤ Real.exp (-(m * t)) * ‖w‖
```
- Por que vale: `E[φ(−s) φ(t)] = E cos(ω(s+t)) = e^{−m(s+t)}`; RP: `|c|² + |Σ aᵢ e^{−m tᵢ}|² ≥ 0`; correlação conexa = `|α|² e^{−mt}`.
- Dependências: `OSProcesso`; Haar em `AddCircle`; transformada de Fourier da lei de Cauchy (se a Mathlib não a tiver, sai de `∫e^{−m|t|}e^{−iωt} = 2m/(m²+ω²)` mais inversão de Fourier).
- Reduz: mostra que as hipóteses de `lacuna_processo` são satisfazíveis por uma medida com massa m > 0.
- NÃO é o campo livre: a medida não é gaussiana e `A` contém só observáveis lineares.
- Alerta de fidelidade: `ProcessoOS` deixa `A` livre (até `A` = constantes satisfaz). Uma versão fiel deve exigir `A` = todas as limitadas mensuráveis de tempo positivo.
- Campo livre genuíno (Ornstein–Uhlenbeck em ℝ → ℝ, ou 4D em S′) exige extensão de Kolmogorov ou Minlos: disponibilidade na Mathlib v4.34.1 NÃO conferida. Não o trate como passo curto.

### Passo 3: núcleo algébrico de F5.3 (Wilson, calibre temporal)
```lean
theorem forma_wilson_cruzado {X : Type*} [MeasurableSpace X] {n N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : Fin n → X → Matrix.unitaryGroup (Fin N) ℂ)
    (hU : ∀ p i j, Measurable fun a => (U p a : Matrix (Fin N) (Fin N) ℂ) i j) :
    ATK.AtaqueYM.FormaRefletida (fun z : X × X =>
      ∑ p, β * (1 - ATK.BaseRedeCalibre.reTr (U p z.1 * (U p z.2)⁻¹)))
```
- Fonte: Osterwalder–Seiler 1978. `Re tr(A B†) = Σᵢⱼ (Re Aᵢⱼ Re Bᵢⱼ + Im Aᵢⱼ Im Bᵢⱼ)`, coeficientes β ≥ 0, entradas com módulo ≤ 1. Não precisa de Peter–Weyl.
- Dependências: `AtaqueYM`, `BaseRedeCalibre`; `rp_de_forma` dá a RP em seguida.
- Reduz: a parte de caracteres das plaquetas que cruzam o plano. NÃO fecha F5.3: falta (3b) decompor a rede `(ℤ/L)ᵈ`, L par, em duas metades `X × X`, e (3c) justificar com Haar a fixação dos elos que cruzam (para observáveis invariantes de calibre).
- Também falta passar de `F` real a complexa e ligar a `DadosOS` (translação discreta; `DadosOS` pede `t : ℝ`).

## 4. O que continua aberto
- O8: medida 4D não abeliana com limite contínuo e lacuna. Nenhum passo acima se aproxima disso.
- B7: boosts por continuação analítica, campos de Wightman, grupo unitário e espectro conjunto. Longo.
- L5: `Corr` fiel e ligação `Wightman` → `YMModel`.
