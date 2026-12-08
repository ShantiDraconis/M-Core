# 0^{∫}

[Índice](../README.md) · grupo: C. Zeros por convenção no Lean (valores-lixo)

## Definição

`∫ f (f não integrável) = 0` por convenção, porque as funções em Lean são totais.

## Comportamento

- o resultado é um zero exato indistinguível do zero legítimo
- proteção: provar `Integrable f`

## Evidência

teorema em `Lib.lean`, **não compilado** (`lixo_integral`)

## O que falta

—

## Ligações

- [NULL^0 (zero exato)](zero-exato.md)
