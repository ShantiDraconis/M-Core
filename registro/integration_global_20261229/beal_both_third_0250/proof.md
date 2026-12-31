# Beal: terceira fatoração nas duas orientações

O commit anterior certificou a terceira fatoração da segunda orientação. Nesta rodada a primeira orientação também é fatorada exatamente, sem perder o fator 2.

Se t⁸=972r⁸+v⁴, t,v ímpares e os fatores coprimos, então L=(t⁴−v²)/2>0, H=(t⁴+v²)/2>0, L+H=t⁴, H−L=v², LH=243r⁸ e gcd(L,H)=1. O lema histórico de alocação coprima, aplicado ao fator par após multiplicação por 16 no lado adequado, dá as duas orientações. As congruências módulo 16 obrigam L=243R⁸, H=W⁸, com RW=r, R par, W ímpar. Logo
t⁴=243R⁸+W⁸ e W⁸=243R⁸+v².
As imagens de potências 8, 4, 2 módulo 5,17,29,41,137 forçam R divisível por cada primo; com a paridade, 27691810 | R. Portanto 27691810 | r.

Na segunda orientação a prova anterior estabelece 95489 | W e 95489 | r. **O fator comum 95489=17·41·137 divide r em ambas**, sem disjunção. Consequentemente 95489 | w, w≥95489, s≥243·95489⁸. No retorno à solução primitiva a⁴+b³=c³, a par:
**95489 | a e a≥1458·95489⁹=962360150221944498884352406995856340873574297522.**
A propriedade de divisibilidade transporta aos expoentes múltiplos diretamente, porque os três fatores são primos distintos; a cota é da potência de quarta base.

Os lemas novos são incondicionais como implicações aritméticas. O produtor universal de exclusão permanece aberto. Campo `FolhasAbertas.beal` agora recebe `ExclusaoResidualDescidaQ4ExactBothThird` através de `beal_iff_exact_both_third`. Os consumidores anteriores foram preservados.

15 declarações adicionadas (13 teoremas, 2 definições), 56 auditorias padrão no delta recompilado, 2 leanchecker com saída zero; 193 módulos nativos reaproveitados; sem novos imports ou nova baixa do registro. Não há demonstração geral de Beal, build integral, merge ou despesa. FINAL_ROOT clássico 0/7.
