# W08_LIAA · BSD refinada: período exato no caso E32
**Base.** O [certificado E32](https://github.com/ShantiDraconis/M-Core/blob/f2d3a403db254474ffc380d4fe9cce2f8559bcfc/certificates/bsd/E32_REFINED_FRONTIER_d11a3f8.json) registra minimalidade, Tamagawa global \(2\), torção \(4\), regulador \(1\) e a redução exata da fórmula.

**Passo em texto.** Para \(E:y^2=x^3-x\), o [período do modelo](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/BSDInvariantes.lean) é a integral de \(1/\sqrt{x^3-x}\) em \((-1,0)\cup(1,\infty)\). As substituições \(x=-t\) e \(x=1/t\), respectivamente, dão em cada trecho
\[
\int_0^1\frac{dt}{\sqrt{t(1-t^2)}}=\tfrac12 B(1/4,1/2)
\]
pela troca \(u=t^2\). Os expoentes \(-3/4\) e \(-1/2\) nas pontas provam finitude; o período é positivo. [Função beta, DLMF §5.12](https://dlmf.nist.gov/5.12). O modelo escolhido e \(E\) são minimais em todos os primos; a fórmula de mudança do discriminante por \(u^{\pm12}\) implica \(v_p(u)=0\) para todo \(p\), logo \(|u|=1\). A mudança de coordenadas no integral então preserva o período. Esse cálculo do período não foi formalizado no Lean aqui.

**Próximo termo faltante.** No exemplo E32, provar finitude de \(\Sha\) e identificar o coeficiente líder com \(B(1/4,1/2)\#\Sha/8\). No O7 geral, a exigência é para cada curva. O7 → MOD transporta uma prova geral caso exista; esta conta local não aciona a ponte.

## Demonstração individual verificada no Lean

O módulo compartilhado com W06 verifica que uma continuação genuína não pode ser identicamente nula, pois seu módulo em \(4\) é ao menos \(1/4\). O período beta deste livro continua demonstrado em texto. Nenhum desses resultados controla \(\Sha\) ou o coeficiente líder em \(1\).

[Fonte Lean](source/W06_BSDLValueFour.lean) · [Relatório de axiomas](source/W06_BSDLValueFour.log).
