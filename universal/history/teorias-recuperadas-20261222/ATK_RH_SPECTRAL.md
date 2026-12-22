# ATK–RH | Materialização espectral auditável

**Escopo:** resultados incondicionais sobre o laplaciano do toro e um teorema condicional de redução de RH. **Não é prova de RH.**

## Teorema A — laplaciano autoadjunto

Seja `T²=(R/2πZ)²`, `H=L²(T²)` e `A=-∂²_x-∂²_y` com domínio `H²(T²)`. A base ortonormal de Fourier `e_{m,n}=(2π)^{-1}exp(i(mx+ny))` diagonaliza `A`: `Ae_{m,n}=(m²+n²)e_{m,n}`. Pela transformada unitária de Fourier, `A` é equivalente ao operador maximal de multiplicação por `m²+n²` em `ℓ²(Z²)`, no domínio `Σ(m²+n²)²|a_{m,n}|²<∞`. Logo `A` é autoadjunto, não negativo e `spec(A)={m²+n²:m,n∈Z}`. O domínio escrito também equivale a `H²(T²)`.

## Teorema B — redução espectral de RH

Seja `ξ` a função xi de Riemann. **Hipótese não demonstrada:** para cada zero `ρ` de `ξ`, existe um autovetor não nulo `vρ` de um operador autoadjunto `B`, com autovalor `(ρ−1/2)/i`. Então `(ρ−1/2)/i` é real, pois autovalores de operadores autoadjuntos são reais. Consequentemente `Re ρ=1/2`. Logo RH decorre dessa hipótese.

**Lacuna essencial:** não foi construído um operador autoadjunto `B` com a correspondência espectral exigida. O laplaciano do toro do Teorema A não satisfaz nenhuma correspondência aqui demonstrada com os zeros de `ξ`.

## Demonstração finita computável

O arquivo `verify.py` verifica, com aritmética racional exata, que a truncagem de Fourier em `(2N+1)²` modos é uma matriz diagonal hermitiana de autovalores reais não negativos. Isso é um **teste finito**, não uma execução do kernel Lean nem uma demonstração da correspondência com `ξ`.

## Estado

- `TORUS_SELFADJOINT`: PROVEN_MATH (demonstração textual)
- `FINITE_MATRIX_CHECK`: EXECUTED (Python, aritmética racional)
- `XI_SPECTRAL_BRIDGE`: OPEN_MATH
- `RH_UNCONDITIONAL`: NOT_PROVEN
- `LEAN_KERNEL`: NOT_EXECUTED
