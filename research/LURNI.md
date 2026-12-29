# Lei Universal de Representação Numérica Integral (LURNI)
Status: norma de pesquisa permanente; não constitui certificação de conjecturas.
## Leis
1. Preservar expressão exata, domínio, classe, origem, orientação, escala, cauda, resíduo, cotas e evidência. Aproximações são projeções rotuladas.
2. Para P real e m natural, T=floor(10^m P)/10^m, tau=P-T. P=T+tau e 0<=tau<10^-m. Para complexos aplicar por componente.
3. Zeros exatos, limites orientados, infinitesimais e fronteiras estendidas são distintos. Não usar underflow como prova de zero. Argumento de zero não definido.
4. Domínios N,Z,Q,R,C, algébricos, transcendentes, hiper-reais, hiperinteiros, ordinais, cardinais, reais estendidos, quatérnios, octônios, vetores, tensores e operadores preservam suas próprias operações. Transferências exigem mapas e hipóteses demonstrados.
5. Preservar quadrantes e planos independentes, termos cruzados, ordem de composição e métricas. Rotação isométrica não anula norma.
6. Em Hilbert, ||r+c||²=||r||²+||c||²+2 Re<r,c>. Cancelamento de projeção não implica cancelamento integral.
7. Para w não nulo, compensação ortogonal c=-<r,w>w/||w||² (convenção linear no primeiro argumento), com redução ||r+c||²=||r||²-|<r,w>|²/||w||².
8. Para Gram periódico, preservar integral completa e cauda. Para índices positivos i,j, média mu=1/4+gcd(i,j)^2/(12ij), e M*tail(M) tende a mu. Formalização Lean pendente.
9. Preservar determinantes simbólicos, resíduos e cotas; divisão exige denominador não nulo. Limites em dimensão fixa não autorizam troca de limites.
10. Não confundir modelo geométrico com produtor aritmético concreto. Equivalência não demonstra nenhum dos lados sem testemunha independente.
11. Aplicar as 205 regras e não circularidade. Separar definição, hipótese, prova em texto, teste, compilação e certificação. Nenhuma baixa terminal sem evidência.
12. Usar representação simbólica ou intervalar certificada conforme necessário; não exigir materialização de infinitos dígitos nem custo redundante.
## Esquema obrigatório
Objeto: expressão, domínio, classe, origem, orientação, escala (quando definida), cauda (quando aplicável), resíduo, cotas, dependências, evidência, estado. Campos inaplicáveis explicitamente tipados; desconhecidos permanecem obrigações, não zeros.
## Integração
Registro: research/exact-tail-parameters-20261229.json. Núcleo existente: atk-kernel/ATK/RiemannConcrete.lean. Novos teoremas exigem compilação e auditoria. FINAL_ROOT não alterado.
