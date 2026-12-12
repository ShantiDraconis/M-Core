# W03_LEXP · P vs NP: o contraexemplo máquina–relógio
**Base.** [LEXP](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/GeneratingLaws/LEXP.lean) é SAT fora de P no modelo [FinTM2 e reduções de Karp](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/LigacaoPNP.lean). Cook–Levin B4 continua reaproveitado. A [definição Mathlib de execução polinomial](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Computability/TuringMachine/Computable.lean) usa um polinômio natural fixado para todas as entradas.

**Redução exata.** Fixe a função booleana \(\chi_{\rm SAT}\), verdadeira precisamente nas palavras de SAT. Para cada máquina \(M\), polinômio \(p\) e palavra binária \(w\), seja \(R(M,p,w)\) a existência de execução que termine no tempo permitido com a saída formalmente codificada de \(\chi_{\rm SAT}(w)\). Então
\[
\mathrm{LEXP}\iff\forall M,p\ \exists w\ \neg R(M,p,w).
\]
Se não existe tal entrada para um par, escolha clássica dá a família de execuções certificadas que habita o tipo de computabilidade polinomial. Reciprocamente, uma máquina que decide SAT fornece as execuções para todas as palavras; sua função booleana é igual a \(\chi_{\rm SAT}\) ponto a ponto. A fórmula inclui palavras malformadas, pois o domínio formal é toda palavra binária.

**Verificação.** O teorema exato foi recompilado no Lean com os tipos ATK reais. O relatório de axiomas está junto ao código.

**Próximo termo faltante.** Para um par fixo, testar sucessivamente palavras e rodar o relógio dá uma busca parcial exata. Provar que termina para *todo* par é o passo universal em aberto. Não basta aumentar o número de máquinas ou o tamanho do teste.
