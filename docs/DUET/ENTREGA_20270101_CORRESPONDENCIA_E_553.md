# Entrega 01/01 — correspondência das 11 folhas e auditoria independente da rodada 553

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515). Registro mestre (M-private 1a42bd8, após #338): **293** UNVERIFIED de 2836, terminal_discharge 0 (lido do arquivo; confere com o relatado pela outra frente). 0/11; 0/7.

## [1] Correspondência (`ATK/Correspondencia11_20270101.lean`, `155152b047ff14c7e34ec20b685be5d3fb75754b7aae2cd61552b94d3e10a76d`)
Um arquivo com a relação provada entre cada folha e o enunciado original, citando os teoremas já no kernel:
- exatas sem hipótese: RH (`Termos.RH.exato`), Beal (`Termos.Beal.exato`), BSD como conjunção (`BSDPortoes.clay_iff`, `full_iff`);
- exatas sob ponte: P vs NP O4 sob B4 (`Termos.PNP.exato`), YM sob OS nos dois sentidos (`ym_iff_O8`);
- só suficiente: NS (B3 ∧ O3 ⇒ enunciado (A) oficial; a volta não está no kernel);
- Hodge: exata no modelo `C` coerente, mas o modelo não é a cohomologia de variedades complexas.
Axiomas: rh, beal, bsd_clay [propext, Classical.choice, Quot.sound]; pnp [propext, Quot.sound]. leanchecker 0; ATKExtra rc 0; ciclos 0.

## Auditoria independente (rodada 553, outra frente; responsável pelo ID segue sendo a outra frente)
- **Tamagawa de y² = x³ − x (32a2):** replay no nosso pino dos 11 módulos (551 → 553): todos rc 0, `native_global_tamagawa_eq_two` e `native_dyadic_factor_eq_two` só com axiomas padrão, leanchecker rc 0, sem sorry, sem native_decide. As definições copiadas em NativeTamagawa551/Global551 (`pontosE0`, `tamagawaLocal`, `fatorTamagawa`, `tamagawa`, `CongruentCurve.E`) batem texto a texto com as do kernel. Insumo de BSD-O7 para uma curva; não é baixa.
- **52 células de fase de RH:** certificam `n^{-it}` para n = 2, 3 em pontos amostrados (erro ≤ 10⁻²⁴). Alimentam a redução de sinal da outra frente (`rs_sign`, RHRSBridge551), que pede `GabckeBound` como hipótese e as 691 008 parcelas da soma principal. Não fecham uma janela sozinhas.

## [7] Bloqueio real: cota de Gabcke
`GabckeBound` (|Z(t) − soma de Riemann–Siegel com 1ª correção| ≤ 0,127·t^(−3/4)) é a peça que falta para checar as janelas da #533 no kernel. A Mathlib do pino tem `hardyZ`, mas não a fórmula de Riemann–Siegel, a função θ, a representação integral de Riemann nem estimativas de ponto de sela. Formalizar Gabcke é projeto de várias semanas, não de uma rodada.

## Autoauditoria
1 Não. 2 Não. 3 Não. 4 Não (o arquivo só cita teoremas existentes, não os repete). 5 Não.
