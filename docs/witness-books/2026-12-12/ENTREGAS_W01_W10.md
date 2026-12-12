# M-Core · Entregas W01–W10

Base inspecionada: `89a10e93fe9fc4874dde4a47320c6b956fdb5346`. Os capítulos abaixo contêm o alvo exato e o ponto de ligação com os termos existentes. **São dez entregas de desenvolvimento, não dez provas terminais.** Não foram emitidos novos certificados.

[Compositor e dez campos](https://github.com/ShantiDraconis/M-Core/blob/89a10e93fe9fc4874dde4a47320c6b956fdb5346/atk-kernel/ATK/GeneratingLaws/ResidualWitnesses.lean) · [Definições do catálogo](https://github.com/ShantiDraconis/M-Core/blob/89a10e93fe9fc4874dde4a47320c6b956fdb5346/atk-kernel/ATK/Termos.lean) · [Manifesto original](manifest.json).

## W01_LEP

**Tipo:** `LEP`, abreviação para `ExclusaoResidualDescida` após desdobrar as definições correspondentes. [Capítulo existente](W01_LEP.md).

**O que já entra na cadeia.** Em uma solução coprima do ramo com os dois primeiros expoentes divisíveis por 4 e o terceiro ímpar, o termo auditado orienta a paridade e força c ≡ 1 (mod 16). A descida recuperada elimina outros ramos.

**Primeiro termo que falta.** Excluir todos os candidatos restantes, inclusive os que satisfazem a congruência. No Lean: aplicar a exclusão a cada candidato com as hipóteses exatas de `ExclusaoResidualDescida`. Congruência compatível não é contradição.

**Evidência reutilizada:** [fonte Lean](source/W01_Residue16.lean), [relatório original](source/W01_Residue16.log).

## W02_LCDU

**Tipo:** `LCDU`, abreviação para `EnstrophyAPrioriBound` após desdobrar as definições correspondentes. [Capítulo existente](W02_LCDU.md).

**O que já entra na cadeia.** De E′/2 + νD ≤ sE e D ≥ 0, segue (Ee⁻ᴬ)′ ≤ 0 quando A′ = 2s. Se A(0)=0 e A≤K no intervalo, obtemos B=E(0)eᴷ. O código já entrega esse transporte.

**Primeiro termo que falta.** Demonstrar A≤K(T,u₀,ν) para a solução genuína, ou outra cota uniforme E≤B no intervalo semiaberto [0,T). Continuidade em cada [0,t] com t<T não fornece a cota ao aproximar T.

**Evidência reutilizada:** [fonte Lean](source/W02_FatorIntegrante.lean), [relatório original](source/W02_FatorIntegrante.log).

## W03_LEXP

**Tipo:** `LEXP`, abreviação para `SATNotInP` após desdobrar as definições correspondentes. [Capítulo existente](W03_LEXP.md).

**O que já entra na cadeia.** O resultado auditado expande SAT ∉ P em ∀ máquina M, ∀ relógio polinomial p, ∃ palavra w, ¬ Success M p SAT w. Cook–Levin é o transporte ao terminal P≠NP.

**Primeiro termo que falta.** Construir ou provar a existência dessa palavra para cada par (M,p). Uma busca parcial, resultados sobre circuitos restritos ou uma coleção finita de máquinas não cobrem a assinatura.

**Evidência reutilizada:** [fonte Lean](source/W03_ExactResidual.lean), [relatório original](source/W03_ExactResidual.log).

## W04_LRAC

**Tipo:** `LRAC H`, abreviação para `KnownCases H` após desdobrar as definições correspondentes. [Capítulo existente](W04_LRAC.md).

**O que já entra na cadeia.** Prova clássica: p=0 usa componentes; p=1 usa Lefschetz (1,1); p=d−1, d≥2, escreve α=h^(d−2)β por Hard Lefschetz e usa (1,1) em β; p=d usa classes de pontos; p>d só tem a classe zero. O produto por h transporta o ciclo de β.

**Primeiro termo que falta.** O combinador Lean exige a realização algébrica genuína nesses casos. Precisam entrar no mesmo H o mapa de classes de ciclos, os resultados clássicos e a compatibilidade com produtos. O combinador sozinho não certifica esses fatos.

**Evidência reutilizada:** [fonte Lean](source/MCore_B5_Casos_Classicos.lean), [relatório original](source/MCore_B5_Casos_Classicos.log).

## W05_LDAR

**Tipo:** `LDAR H`, abreviação para `MiddleCodimension H` após desdobrar as definições correspondentes. [Capítulo existente](W05_LDAR.md).

**O que já entra na cadeia.** O detector em coordenadas racionais para P²×P² é auditado. O resultado em texto abaixo cobre também fibrados projetivos de posto 3 sobre superfícies.

**Primeiro termo que falta.** Para cada X projetiva lisa, cada p intermediário e cada α racional de tipo (p,p), produzir um ciclo racional com classe α. Em dimensão quatro, a rota ortogonal exige detector para todo resíduo primitivo não nulo; o caso abaixo só preenche o elo em uma família.

**Evidência reutilizada:** [fonte Lean](source/W05_ProductDetector.lean), [relatório original](source/W05_ProductDetector.log).

## W06_LCPB

**Tipo:** `LCPB`, abreviação para `GrossZagierKolyvagin modeloCompleto` após desdobrar as definições correspondentes. [Capítulo existente](W06_LCPB.md).

**O que já entra na cadeia.** A igualdade para posto analítico 0 ou 1 é clássica sobre ℚ (Gross–Zagier, Kolyvagin e modularidade; [descrição de Andrew Wiles](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)); a cota Lean longe do centro garante que a função inteira compatível não é identicamente nula. Nenhuma cota em s=4 demonstra um valor em s=1.

**Primeiro termo que falta.** Importar a prova clássica ou formalizá-la e transportar o posto da mesma curva, com a continuação da mesma função L. Não substituir o teorema pelo nome `GrossZagierKolyvagin`, que nesse arquivo apenas dá nome à proposição.

**Evidência reutilizada:** [fonte Lean](source/W06_BSDLValueFour.lean), [relatório original](source/W06_BSDLValueFour.log).

## W07_LCPS

**Tipo:** `LCPS`, abreviação para `RankOpen modeloCompleto` após desdobrar as definições correspondentes. [Capítulo existente](W07_LCPS.md).

**O que já entra na cadeia.** W06 e W07 juntas equivalem à igualdade clássica dos postos no modelo. O transporte auditado não precisa assumir W08. O teste de paridade do sinal em W07 é necessário, não determina o posto.

**Primeiro termo que falta.** Entregar r_alg(E)=r_an(E) para cada E de posto analítico ≥2. Em particular, as duas desigualdades precisam comparar os postos da mesma curva. A equivalência auditada não produz nenhuma delas.

**Evidência reutilizada:** [fonte Lean](source/BSDRankUnconditionalBridge.lean), [relatório original](source/BSDRankUnconditionalBridge.log).

## W08_LIAA

**Tipo:** `LIAA`, abreviação para `RefinedOpen modeloCompleto` após desdobrar as definições correspondentes. [Capítulo existente](W08_LIAA.md).

**O que já entra na cadeia.** No caso E32, o capítulo demonstra em texto a expressão beta do período. O projeto tem certificado separado da minimização e do fator Tamagawa. A cota em s=4 é compartilhada; não é certificado da fórmula refinada.

**Primeiro termo que falta.** Provar finitude de Sha(E) e a fórmula do coeficiente líder para toda E. Mesmo na rota E32, uma conta numérica e um período exato não dão, por si, o valor central exato nem a ordem de Sha.

**Evidência reutilizada:** [fonte Lean](source/W06_BSDLValueFour.lean), [relatório original](source/W06_BSDLValueFour.log) (escopo: a cota compartilhada). [Certificado de Tamagawa](https://github.com/ShantiDraconis/M-Core/blob/149977a306cf831490ed27101cdf2504ae30bd31/certificates/bsd/E32_TAMAGAWA_GLOBAL_2c80ada.json)

## W09_LRQ

**Tipo:** `LRQ Y`, abreviação para `OSReconstruction Y` após desdobrar as definições correspondentes. [Capítulo existente](W09_LRQ.md).

**O que já entra na cadeia.** Continuidade forte por contrações e convergência diagonal, mais o transporte semigrupo de W10_W09_DecayTransport. Para Pₜ simétrico, ‖Pₜv‖²=Re⟨v,P₂ₜv⟩ converte a taxa na norma no subespaço centrado.

**Primeiro termo que falta.** Construir a reconstrução genuína de (G,μ) que satisfaz os axiomas OS, identificar a teoria quântica da mesma medida, e demonstrar a lacuna do mesmo Hamiltoniano a partir da taxa. Uma estimativa para um semigrupo abstrato não estabelece essas identificações.

**Evidência reutilizada:** [fonte Lean](source/W09_OSDiagonalContinuity.lean), [relatório original](source/W09_OSDiagonalContinuity.log).

## W10_LELE

**Tipo:** `LELE Y`, abreviação para `ConstructiveYM4D Y` após desdobrar as definições correspondentes. [Capítulo existente](W10_LELE.md).

**O que já entra na cadeia.** Uma taxa m>0 uniforme em unidades físicas passa ao limite pontual dos correlatores nas hipóteses auditadas. O contraexemplo mₙ=1/(n+1) impede inferir uniformidade de positividade em cada corte.

**Primeiro termo que falta.** Para cada G compacto simples, construir μ contínua 4D que satisfaça os axiomas OS e demonstrar uma taxa m>0 sobrevivendo aos limites. É esse μ com prova de clustering que entra em W09, não um marcador positivo por corte.

**Evidência reutilizada:** [fonte Lean](source/W10_Uniformity.lean), [relatório original](source/W10_Uniformity.log).


## W05 · Prova em texto numa família de quatro-dobras

Seja S uma superfície complexa lisa, conexa e projetiva e E um fibrado vetorial algébrico de posto 3. Ponha X=P(E), π:X→S e ξ=c₁(O_X(1)). Toda classe de Hodge racional de grau 4 em X é algébrica. Em particular, todo resíduo primitivo não nulo nessa família tem um detector algébrico.

1. Pela fórmula cohomológica do fibrado projetivo, em grau 4 toda classe se decompõe unicamente como α=π*β₄+ξ·π*β₂+qξ², com βᵢ∈Hⁱ(S,ℚ), q∈ℚ. Como π* preserva tipo e ξ é (1,1), a decomposição com os deslocamentos de tipos é uma decomposição de estruturas de Hodge. Para α de tipo (2,2), β₂ é (1,1) e β₄ é (2,2).
2. A cohomologia de topo de S é gerada pela classe de um ponto s. Escreva β₄=a[s]. Por Lefschetz (1,1) racional, existe um divisor racional D com classe β₂. Se h=c₁^CH(O_X(1)), o ciclo racional explícito C=aπ*[s]+h·π*D+q h² em CH²(X)⊗ℚ tem classe α. Isso usa a compatibilidade do mapa de ciclos com o pullback liso, produtos e primeira classe de Chern.
3. Fixe uma polarização em X. Se α=r é primitiva e não nula, a forma de interseção em grau 4 satisfaz ∫_X r∪r>0 pelas relações bilineares de Hodge–Riemann. O ciclo C acima é, portanto, um detector: Q(r,[C])=Q(r,r)>0. Para a assinatura que exige uma única superfície, escreva C como combinação racional finita de superfícies; se todas tivessem emparelhamento zero, o emparelhamento com C seria zero. Pelo menos uma detecta r.

Essa prova usa resultados clássicos, não assume Hodge residual para X. É um caso geométrico em texto, sem nova execução Lean; não elimina a obrigação sobre quatro-dobras arbitrárias. [Voisin, fórmulas de fibrado projetivo](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/jdgvoisin.pdf).

## Composição, auditoria e limites

- W06 + W07: igualdade clássica dos postos, **se** as duas provas de entrada forem dadas; ver [ponte auditada](source/BSDRankUnconditionalBridge.lean).
- W10 → W09: W10 fornece dados e taxa; W09 converte no resultado reconstruído, **se** seu teorema genuíno for provado. [Elo de decaimento existente](W10_W09_DecayTransport.md).
- Os logs vinculados são evidência histórica das declarações que nomeiam. Não atestam as assinaturas terminais. Para promover uma testemunha, confira o tipo elaborado no modelo fixado, compile a declaração que fornece o produtor e audite suas dependências transitivas com `#print axioms`. Não conte uma hipótese equivalente à conclusão como fornecedor da prova.
- O pacote real é `ResidualWitnesses H Y` e a função `rootFromWitnesses` também recebe `ATK.Termos.RH.produtor`. Nenhuma entrada foi preenchida por suposição, exemplo ou resultado condicional.
