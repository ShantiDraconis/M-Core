# W10 → W09: da cota das correlações à norma do semigrupo

**Transporte auxiliar verificado.** O teorema importa a prova escalar de W10 e converte sua conclusão numa estimativa de norma sobre o espaço centrado do semigrupo simétrico de W09.

Para todo vetor centrado \(v\) e \(t\ge0\), simetria e a lei de semigrupo dão
\[
\|P_t v\|^2
=\Re\langle P_t v,P_t v\rangle
=\Re\langle v,P_{2t}v\rangle.
\]
As hipóteses de W10 (convergência da correlação, da variância e dos tempos físicos, e uma taxa uniforme \(m\) nos cortes) dão \(|\Re\langle v,P_{2t}v\rangle|\le\|v\|^2e^{-2mt}\). Tomando a raiz não negativa, segue \(\|P_t v\|\le\|v\|e^{-mt}\), sem dividir por uma norma e também para \(v=0\).

**Dependência direcionada:** `uniform_clustering_survives_correlator_limit` → `norm_decay_from_cutoff_limits`. O teorema de W10 não importa essa conclusão de W09. A reciprocidade temática dos livros não cria circularidade entre essas duas declarações.

**Ainda aberto no modelo de Yang–Mills:** construir o espaço centrado e o semigrupo da teoria genuína 4D, demonstrar a convergência das correlações reguladas para esse mesmo objeto e fornecer \(m>0\) independente do corte. Este elo não certifica W09 nem W10 como testemunha terminal.

[W10: cota uniforme](W10_LELE.md) · [W09: reconstrução](W09_LRQ.md) · [Arquivo Lean](source/W10_W09_DecayTransport.lean) · [Log de axiomas](source/W10_W09_DecayTransport.log) · [Registro de verificação](W10_W09_DecayTransport.json).

**Reprodução.** Compile primeiro `source/W10_Uniformity.lean` para `W10_Uniformity.olean` com Lean 4.35.0 e o Mathlib fixado. Inclua o diretório do objeto no `LEAN_PATH` e compile `source/W10_W09_DecayTransport.lean`.
