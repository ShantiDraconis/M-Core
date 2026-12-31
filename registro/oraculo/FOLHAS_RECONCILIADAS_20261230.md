# FINAL_ROOT — folhas reconciliadas (30/12/2026)

A integração `d4636fcccfe3136cf300b043f18a61ba2c1eb83b` contém cinco tipos residuais atualizados; as onze folhas continuam abertas. Este arquivo complementa a extração bruta histórica, não altera o enunciado nem prova um termo.

Certificado #475: fonte idêntica (`b3c0471e9396d66b1ce7733e1d913a71f492a56d`), build/leanchecker PASS no escopo do certificado. 2 campos preenchidos independentemente (B3 e Mordell–Weil); modularidade derivada de O7. Quatro metadados permanecem exigidos.

| Campo | Fronteira atual | Estado |
|---|---|---|
| rh | `ATK.RiemannConcrete.CompressionUnbounded` | WITNESS_REQUIRED |
| beal | `ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactEvenLift` | WITNESS_REQUIRED |
| nsO3 | `ATK.NSSpectralEnergyWindow.MinimalAngularResidual` | WITNESS_REQUIRED |
| pnp | `SATLengthRecordDivergence` | WITNESS_REQUIRED |
| bsdB6 | `BSD.ponteB6 ATK.BSDRefinada.modeloCompleto` | WITNESS_REQUIRED |
| bsdO6 | `BSD.produtorO6 ATK.BSDRefinada.modeloCompleto` | WITNESS_REQUIRED |
| bsdO7 | `ATK.BSDRefinedFiniteForced.ExactRealCrossProductGlobal` | WITNESS_REQUIRED |
| hodgeB5 | `Hodge.ponteB5 H` | WITNESS_REQUIRED |
| hodgeO5 | `Hodge.produtorO5 H` | WITNESS_REQUIRED |
| ymB7 | `YM.ponteB7 Y` | WITNESS_REQUIRED |
| ymO8 | `YM.produtorO8 Y` | WITNESS_REQUIRED |

## rh

∀ B : ℝ, ∃ N : ℕ, B < Σ_{n<N} exactCompression n; exactCompression n = 1−DN(n+1)/DN(n) se DN(n)≠0, senão 1. Alternativa diádica: ∀ B,∃ J, B<Σ_{j<J}(1−DN(2^(j+1))/DN(2^j)).

Região DLVP c/log(|t|+3) com c>0 existencial; D_N=det Γ_N/det G_N, positividade dos determinantes; G_{h,k}=(log 2π−γ+T_h+T_k+U_{h,k})/(hk), U=Σ(n mod h)(n mod k)(1/n−1/(n+1)), cauda ≤(h−1)(k−1)/(N+1); DN(5)≥1/7322; equivalência diádica e balanço dual; eta/zeta com caudas e derivadas; infimum/supremum com caso vazio explícito; exclusão retangular EM4 em [9/16,15/16]×[14,15] certificada aritmeticamente, transporte analítico ainda não todo no kernel; Liouville unilateral tem equivalências no kernel. Contramodelos refutam simetria isolada, não RH.

**Falta:** Demonstrar divergência do orçamento concreto de compressão (ou encontrar zero ζ genuíno fora da reta). Nenhuma aproximação ou normalização substitui o defeito real.

Evidência: [#446](https://github.com/ShantiDraconis/M-Core/pull/446) · [#450](https://github.com/ShantiDraconis/M-Core/pull/450) · [#468](https://github.com/ShantiDraconis/M-Core/pull/468) · [#472](https://github.com/ShantiDraconis/M-Core/pull/472) · [#473](https://github.com/ShantiDraconis/M-Core/pull/473) · [#474](https://github.com/ShantiDraconis/M-Core/pull/474) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475) · [#477](https://github.com/ShantiDraconis/M-Core/pull/477) · [#485](https://github.com/ShantiDraconis/M-Core/pull/485) · [#487](https://github.com/ShantiDraconis/M-Core/pull/487) · [#489](https://github.com/ShantiDraconis/M-Core/pull/489) · [#490](https://github.com/ShantiDraconis/M-Core/pull/490) · [#492](https://github.com/ShantiDraconis/M-Core/pull/492) · [#493](https://github.com/ShantiDraconis/M-Core/pull/493)

## beal

∀ a,b,c,x,y,z>0, x,y,z>2, coprimos e guardas residuais/Q4, a^x+b^y≠c^z. Assinaturas reduzidas: expoentes 4 ou primo ímpar.

Descidas 3 e 4 e três famílias (4,4,2); filtros de primo, quarta potência, separações coprimas, 41, produto 17·41·137, primo 5, levantamentos pares e mod 7, todas orientações certificadas; Darmon–Merel: quadrado 6,9/primos≥5; cubo 4/primos≥5.

**Falta:** Excluir integralmente o domínio residual filtrado. Q4–Q7 e FLT/B8 nas rotas que os usam permanecem sem produtor terminal geral.

Evidência: [#469](https://github.com/ShantiDraconis/M-Core/pull/469) · [#471](https://github.com/ShantiDraconis/M-Core/pull/471) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475) · [#486](https://github.com/ShantiDraconis/M-Core/pull/486) · [#487](https://github.com/ShantiDraconis/M-Core/pull/487)

## nsO3

Para ν>0, S Schwartz div S=0, se ¬PicardAngularCertificate ν hν S e angularCap(4π²ν)<momentPower 1(v0S S), existe solução Fourier genuína em [0,T] e t<T com momentPower 1(v(t))≤angularCap(4π²ν)=8ν²/π.

B3 e ligação A certificadas; janela de energia substitui sobreviver até T_seguro fixo; κ=c²/((337/12)π²(I₁+1)), safeTime=A²/(4cκ²); faixa espectral, piso integrado, variância radial, Picard angular, face de igualdade e dados pequenos removidos onde as hipóteses valem. Dois guardas independentes em #470. C forçada externa #463 certificada, NÃO A. 

**Falta:** Provar entrada angular para todos os dados genuínos ainda supercríticos que não têm certificado Picard; ou outra continuação global suficiente para A.

Evidência: [#41](https://github.com/ShantiDraconis/M-Core/pull/41) · [#59](https://github.com/ShantiDraconis/M-Core/pull/59) · [#463](https://github.com/ShantiDraconis/M-Core/pull/463) · [#469](https://github.com/ShantiDraconis/M-Core/pull/469) · [#470](https://github.com/ShantiDraconis/M-Core/pull/470) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475)

## pnp

∀ A : TM2Computable cod encodeBool SATCharacteristic, Tendsto (MCore.Accumulated.lengthRecord A) atTop atTop. Equivalentemente ∀ A,K,N, ∃ w, N≤|w| ∧ (|w|+2)^K<1+runtime A w.

Cook–Levin e modelo fiel certificados; característica SAT única; recorde finito monotônico e testemunha atingida; pole Norte da dominância é equivalente ao recorde, não um limite medido por uma máquina. D3, colisão e recorrência permanecem abertos.

**Falta:** Provar a divergência universal do recorde para toda máquina correta; ou, na rota de refutação, exibir algoritmo polinomial correto. Os bloqueios de D3/G21 não estão habitados.

Evidência: [#59](https://github.com/ShantiDraconis/M-Core/pull/59) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475)

## bsdB6

∀ E : modeloCompleto.Curve, analyticRank E≤1 → rank E=analyticRank E.

Caso E32 e modelos locais conservados; transporte de pontos racionais como subespaço fixo de extensão quadrática, sem impor rank 1 em toda extensão no teorema de espaço fixo; sinal funcional determina paridade da ordem analítica; consumidor B6 para linha racional com sinal e dados auxiliares explícitos. #466 recupera B6 de BSD completo (não é prova independente).

**Falta:** Formalizar Gross–Zagier–Kolyvagin universal no domínio genuíno: existência dos dados quadráticos/Heegner, não torção, estimativa de posto e correspondência analítica. Não basta a paridade.

Evidência: [#24](https://github.com/ShantiDraconis/M-Core/pull/24) · [#466](https://github.com/ShantiDraconis/M-Core/pull/466) · [#469](https://github.com/ShantiDraconis/M-Core/pull/469)

## bsdO6

∀ E, 2≤analyticRank E → QualifiedZero .arithmeticRank (rank E−analyticRank E) [diferença em ℤ]; equivalente a igualdade de postos.

Diferença de postos inteira e condição |diferença|<1 exatamente equivalente; separação por posto analítico; B6 e O6 podem ser recuperados de um produtor universal de posto. Decomposição negativa BSD e resíduos orientados sem colapsar.

**Falta:** Demonstração geral do posto para analyticRank≥2, na família genuína; nenhuma testemunha atual cobre essa região.

Evidência: [#466](https://github.com/ShantiDraconis/M-Core/pull/466) · [#469](https://github.com/ShantiDraconis/M-Core/pull/469)

## bsdO7

∀ E/ℚ elíptica, ∃ Lc : LFunctionContinued E, Re(coefLider Lc)·ordemTorsao(E)²=periodo(E)·regulador(E)·tamagawa(E)·Nat.card(sha E).

Finitude de Sha decorre da identidade exata (coeficiente principal não nulo; Nat.card de infinito é zero exato discreto); componente imaginária do coeficiente provada nula por conjugação; produto real mantém todos fatores e quadrado positivo da torção; balanço orientado igual a 1; integral do período controla caudas e reduz integrabilidade a compacto. Modularidade interna segue de O7 (continuação e ordem finita), não certificado independente de Wiles.

**Falta:** Identidade do coeficiente e continuação para toda curva. Não é necessário um produtor separado de finitude de Sha nesta rota.

Evidência: [#466](https://github.com/ShantiDraconis/M-Core/pull/466) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475)

## hodgeB5

∀ X suave projetiva,p,α classe racional Hodge, (p≤1 ∨ dim X≤p+1) → α algébrica.

 Coordenadas racionais do quociente PointResidual, anulação exata de todas ⇔ caso conhecido com modelo Coerente. #466 B5 é projeção de Hodge completa, não demonstração independente.

**Falta:** Construir fidelidade geométrica/cohomológica completa, normalização genuína da classe de ciclo e portar Lefschetz (1,1), Lefschetz difícil e extremos para o modelo H.

Evidência: [#466](https://github.com/ShantiDraconis/M-Core/pull/466) · [#477](https://github.com/ShantiDraconis/M-Core/pull/477)

## hodgeO5

∀ X,p,α classe Hodge racional, 2≤p ∧ p+2≤dim X → α algébrica; equivalentemente quociente racional PointResidual nulo, todas coordenadas nulas.

Quociente preserva vetor exato, nenhuma norma artificial; 

**Falta:** Realizar algebricamente uma base de todas as classes admissíveis nas codimensões do meio e transportar fielmente para o problema clássico.

Evidência: [#477](https://github.com/ShantiDraconis/M-Core/pull/477)

## ymB7

∀ G μ, OSAxioms G μ → IsQuantumYM G (reconstruct μ) ∧ ∀ m, ClusterRate μ m → GapAtLeast (reconstruct μ) m.

Reconstrução funcional e forma de transporte do supremo das taxas ao gap; positividade de transferência e decaimento temporal em lattice finito; reconstrução OS abstrata ainda depende dos predicados livres. 

**Falta:** Modelo Y fiel de medida euclidiana/teoria Wightman 4D, axiomas OS comprovados e reconstrução com transferência do gap; não decorre de simetria ou espectro finito.

Evidência: [#469](https://github.com/ShantiDraconis/M-Core/pull/469) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475)

## ymO8

∀ G compacto simples, ∃ μ, OSAxioms G μ ∧ ∃ m>0, ClusterRate μ m; equivalente a clusterRateMargin M G>0.

Ação Wilson genuína finita SU(N), orçamento Doeblin 2|β|L^d(d+1)^2(1+card N)+log a; a=1/L, β=log L/[32L³(1+card N)] em d=3 espacial produz orçamento 0 e decaimento ‖S_L^n‖≤exp(−n/L). Transferência positiva finita; nenhum limite contínuo construído.

**Falta:** Construção de medida 4D não trivial para todo compacto simples e passagem volume/UV ao limite contínuo com clustering positivo uniforme e fidelidade. A família finita forte acoplamento não demonstra o contínuo físico.

Evidência: [#469](https://github.com/ShantiDraconis/M-Core/pull/469) · [#475](https://github.com/ShantiDraconis/M-Core/pull/475)

PR #494: 15 classes propostas, ainda aberta. O grafo não é o número de folhas. Nenhuma nova prova terminal.
