# Navier–Stokes — fronteira angular crítica fechada, 30/12/2026

**Escopo:** modelo Fourier genuíno já integrado. Não se presume regularidade
global dos dados gerais. O teorema global é restrito à classe descrita; O3
universal continua aberto. Sem novas dependências de importação.

Para uma fatia contínua com decaimento suficiente, escreva
X = ∫ r|f|², E = ∫ r²|f|², Y = ∫ r³|f|², r = |ξ|.
Se X>0, a variância radial integral preserva a cauda:

**X ∫ r(r−E/X)²|f|² = XY−E² > 0.**

A igualdade escalar hipotética obrigaria a densidade contínua não nula a
viver numa única esfera. A positividade da medida de qualquer aberto
não vazio torna isso impossível. A prova usa a identidade integral exata,
a igualdade quase em toda parte e a continuidade, sem truncamento.

Com K²=2π⁵, J=∫ r|f| |Bq f|, J² ≤ K²YE² < K²XY².
Se X=L=c²/K²>0, J<cY, e a derivada real do momento crítico satisfaz X'<0.
A derivada à direita fornece uma fatia estritamente subcrítica
efetivamente atingida antes do horizonte local. O consumidor anterior
continua válido por unicidade e estimativa de enstrofia.

Portanto o critério agora é **X≤L=8ν²/π, incluindo a igualdade**.
A testemunha não vazia da nova face é o campo Schwartz de Gauss
gaussianSwirl(√(6/π)) para ν=1, cujo momento exato é 8/π. Ele não
está na classe angular estrita anterior e é global no modelo. Não se alega
exclusão de todos os outros testes anteriores para esse exemplo.

Um datum que falhasse globalmente teria X(t)>L em toda fatia genuína.
Da interpolação X²≤AE, com A=Q₀, segue

**A(t)²+4cL²(t−s)<A(s)², 0≤s<t<T.**

Logo a desigualdade não estrita inversa em uma janela de comprimento
positivo já implica regularidade global. A fatia exatamente em
τ=A(0)²/(1024ν⁵), se genuinamente disponível, basta.
Não se conclui sua existência universal.

## Consumidor original

FolhasAbertas.nsO3 passa a HighDataAboveAngularCap: apenas dados iniciais
estritamente acima do cap que sobrevivem aos outros testes certificados;
a fatia a produzir pode estar no cap fechado. A equivalência original com
EnstrophyAPrioriBound modeloNS é demonstrada nos dois sentidos.
Não há nova testemunha universal nem baixa no registro mestre.

Lean 4.35.0, Mathlib pin 56a00585: dois módulos recompilados e dois
leanchecker exit 0, 294 declarações únicas auditadas somente com axiomas
padrão. 15 novas declarações (14 teoremas e uma definição).
O cache de 195 módulos é preservado; 193 não foram recompilados.
Os consumidores lacunas_de_folhas, alvo_de_folhas, folhas_de_lacunas e
final_root_iff_folhas foram verificados no mesmo replay. Não é build
integral do repositório nem autorização de merge. Nenhuma despesa adicional.
