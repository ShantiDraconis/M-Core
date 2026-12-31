# Prévia certificada da rodada 531 — vetor integral de ordem, Beal

Para naturais positivos com a,b≥2, c>0, x,y,z>0 e gcd(a,b)=1, toda identidade real a^x+b^y=c^z satisfaz simultaneamente:

* Ω(gcd(y,z)) ≤ ω(a)+1_{2 | gcd(y,z)}.
* Ω(gcd(x,z)) ≤ ω(b)+1_{2 | gcd(x,z)}.
* Ω_odd(gcd(x,y)) ≤ ω(c).

Aqui Ω conta todos os fatores primos com multiplicidade, ω conta os primos distintos, Ω_odd preserva todas as multiplicidades exceto o fator 2. A perda máxima de uma unidade no primeiro fator diádico não é uma aproximação. A prova utiliza o vetor integral de todos os fatores do expoente comum e não pressupõe que o expoente seja coprimo com a base isolada.

## Produtor
Para p primo ímpar e diferença primitiva C=B+d:
Q=(C^p-B^p)/d, implementado sem divisão pelo quociente geométrico original.
Se uma prima r divide d e Q, então r=p, pelo polinômio de quociente reduzido mod r.
Se p divide d, LTE demonstra v_p(Q)=1. Como B≥2 e Q>p, existe primo r diferente de p dividindo Q; necessariamente é novo, isto é, r não divide d.
Para p=2 após uma etapa dyádica anterior, as bases são quadrados. Se d é par, ambas são quadrados ímpares, logo Q=B+C é 2 mod 4; Q>2 garante um primo ímpar novo. No primeiro passo dyádico a perda é explicitamente no máximo 1.

Na orientação soma com p ímpar, A+B divide A^p+B^p. O quociente excede p para A,B≥2, pois 2^(p−1)>p. A congruência do quociente assinado e LTE também isolam um primo novo, inclusive na ramificação. Indução preserva a diversidade de primos e todas as multiplicidades dos expoentes.

## Estado
Este é um produtor de condições necessárias universais sobre soluções primitivas com bases dos somandos ≥2. Não exclui todas as configurações primitivas, por exemplo expoentes com gcd par pequeno ou gcd=1, e não resolve Beal. Casos de base unitária permanecem tratados pelos produtores históricos. Nenhuma folha terminal ou obrigação oficial baixada sem prova de exclusão original.
