# 0^{ℕ−}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`(2 : ℕ) - 3 = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: hipótese `b ≤ a` ou usar ℤ

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_natsub`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
