# 0^{sInf}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`sInf (∅ : Set ℝ) = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: provar conjunto não vazio e limitado

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_sinf`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
