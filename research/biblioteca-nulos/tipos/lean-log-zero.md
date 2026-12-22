# 0^{log}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`Real.log 0 = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: hipótese de positividade

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_log`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
