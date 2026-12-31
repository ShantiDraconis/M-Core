# Terceira fatoração coprima — assinatura cúbica-quártica

Base: `e06acedd7a4cb768997e40a59506342762a221e2`. Lean 4.35.0, Mathlib 56a00585.
A hipótese é uma **solução positiva primitiva** de a⁴+b³=c³, com a par (a.Coprime b).

O segundo desdobramento preservado produz duas alocações:
- t⁸=972r⁸+v⁴, com r par. As restrições já demonstradas 5|r e 41|r combinam-se com 2|r em 410|r.
- 4t⁸=243r⁸+v⁴, com t,v ímpares. Com L=2t⁴−v²>0, H=2t⁴+v², tem-se LH=243r⁸ e gcd(L,H)=1. De (16L)H=3888r⁸, o lema histórico de alocação coprima dá L=R⁸, H=243W⁸ (a orientação inversa é impossível módulo 16). Assim RW=r, gcd(R,W)=1, 4t⁴=R⁸+243W⁸ e 243W⁸=R⁸+2v².

As imagens finitas exatas de potências 8, 4 e 2 módulo 17, 41 e 137 demonstram que W é divisível pelos três primos. Portanto 95489|W e 95489|r. Os testes são termos `decide` sobre domínios finitos completos, não aproximações, limites de busca de bases ou axiomas nativos.

Nos dois ramos obtêm-se 410≤w, s≥972·410⁸ e a=6us com u≥410. Logo
**a≥5832·410⁹=1909291441385580552000000000**,
quatro bilhões de vezes a cota anterior, e 41|a, com 410|a ou 95489|a.
Para expoentes múltiplos, o produto de primos distintos transporta-se da potência à base original; a cota aplica-se à potência correspondente.

O produtor preenche o filtro `Q4CubicThirdRestriction` de toda solução pertinente e o consumidor original `FolhasAbertas.beal` passa à obrigação `ExclusaoResidualDescidaQ4ExactThird`. O bicondicional preserva a Beal original; a exclusão universal das soluções restantes **não foi demonstrada**.

41 declarações auditadas nos dois módulos recompilados; 2 leanchecker com saída 0. 193 módulos do cache nativo preservados. Sem novos imports. Consumidores fora deste cache não foram recompilados; não há build integral, baixa oficial, merge ou execução Railway. FINAL_ROOT 0/7, registro mestre 563 pendências. A alternativa externa NS(C) na main é separada da folha NS(A), não alterada neste delta.
