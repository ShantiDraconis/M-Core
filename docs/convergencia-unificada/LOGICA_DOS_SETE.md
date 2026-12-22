# A lógica dos sete (22/12/2026)

Duas frentes, por decisão do titular: **A** (ataque lógico por redução, contradição e transferência, buscando certificado clássico) e **B** (classe lógica e o que uma independência significaria). Nenhuma fecha w_i clássico; FINAL_ROOT_CLASSICAL continua 0/7.

## Frente B — classe lógica (kernel: `ATK/LogicaClassica.lean`)

| w_i | Classe | No kernel | Consequência |
| --- | --- | --- | --- |
| Beal | Π⁰₁ | `beal_pi01` (caixas decidíveis), `beal_falso_certificado` | Se falso, há uma caixa finita que `decide` rejeita; se independente de ZFC, é verdadeiro em ℕ. |
| RH | Π⁰₁ (Davis–Matiyasevich–Robinson) | `RH_Pi01` PROOF_REQUIRED (a equivalência decidível não está no kernel) | Mesma consequência que Beal, quando `RH_Pi01` fechar. |
| P vs NP | Π⁰₂ | não formalizado | Independência exigiria modelos não padrão de aritmética com máquinas; consistência só relativa (Gödel II). |
| NS (A) | análise (funções reais) | — | Acima da hierarquia aritmética; independência exigiria modelos alternativos da análise. |
| YM (forma OS) | análise (medidas, distribuições) | — | Idem. |
| BSD | Π⁰₁ ∧ … mistura (posto, L-série) | — | Parte do posto é aritmética sobre curvas; não classificada no kernel. |
| Hodge | geometria (cohomologia) | — | Idem a NS/YM. |

Ponto central: para um Π⁰₁ (Beal, RH), "não ter solução clássica" no sentido de independência implicaria a verdade. A frente B não pode mostrar que Beal ou RH "nunca terão solução": o kernel mostra o contrário, que um Beal falso tem refutação finita.

## Frente A — ataque lógico (estratégias tentadas e a lacuna exata)

| w_i | Redução / equivalência | Contradição / refutação | Transferência | Lacuna exata |
| --- | --- | --- | --- | --- |
| RH | RH ⟺ inf D_N = 0 (interno); TN ⇒ RH | variantes refutadas: janela isolada, ordem 3 em toda janela, RH.2 sem gênero, RH.4 finito | hiper-reais (`TruncamentoCauda`) só reescrevem limites; não decidem | RH.1 (TN de aXi) ou cota D_N → 0 |
| Beal | Beal ⟺ ∀ B, caixa B (Π⁰₁) | caixa 10 no kernel; famílias 3∣mdc e 4∣mdc sem solução (FLT3/FLT4) | — | ternos sem 3 ou 4 no mdc, e.g. (3,3,4), (5,5,5) |
| NS | (A) ⟺ modelo genuíno; comparação y' ≤ −ay + by³ | comparação explode para dado grande (refutação da variante) | — | NS.1 + dados grandes |
| PNP | P ≠ NP ⟺ SAT ∉ P (modelo) | — | — | cota inferior de circuitos para todo n |
| BSD | posto ⟺ ordem em s = 1 (sob modularidade e MW) | — | — | modularidade/MW formalizados e a igualdade de postos |
| YM | YM_OS (OS + Wilson) | família nula é gaussiana (cláusula necessária) | — | construção do limite contínuo |
| Hodge | enunciado paramétrico; ℙᴺ(ℂ) variedade complexa | — | — | X(ℂ) subvariedade, de Rham, classe de ciclo |

## Truncamento e cauda (kernel: `ATK/TruncamentoCauda.lean`)

`cauda_decide` (P(A) = P(B) ∧ T(A) < T(B) ⇒ A < B em grupo ordenado), `tres_com_parte_padrao_um` (1 − ε < 1 < 1 + ε, todos com parte padrão 1, hiper-reais da Mathlib), `estrita_nao_passa_ao_limite` (1 + 10⁻ᴺ > 1 e → 1). Em ℕ não há cauda (`nat_sem_cauda`): o contraexemplo de `decodeCircuitCore_size_lt` (combustível Nat = 1) não é afetado.
