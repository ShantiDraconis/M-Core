# 0^{√}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`Real.sqrt (-1) = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: hipótese `0 ≤ x`

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_sqrt`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
