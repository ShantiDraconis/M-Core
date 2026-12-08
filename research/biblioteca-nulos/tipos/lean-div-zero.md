# 0^{div}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`(a : ℝ) / 0 = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: hipótese `b ≠ 0`

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_div`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
- [I^{0/0}](ind-0-sobre-0.md)
- [I^{polo}](polo.md)
- família [08 Zero](../familias/f08-zero.md)
