# Extensão local da Mathlib: Hodge afim

Reutiliza a Mathlib fixada em `56a005855ea17e0b0958f73ec801ae140b0a1679` e Lean 4.35.0. Não substitui nem bifurca a Mathlib.

`HodgeAffine.lean` formaliza o conjunto topológico de pontos complexos dado por equações polinomiais: fechado no espaço de coordenadas; mapas polinomiais contínuos; abertos principais; continuidade das frações regulares nesses abertos. As quatro declarações foram verificadas localmente; ver [auditoria de axiomas](HodgeAffine.audit.txt).

Para reproduzir com o cache da revisão fixada, na pasta `atk-kernel`:

```sh
lake build ATK.MathlibBridge.HodgeAffine
```

O próximo elo é identificar esses pontos e abertos principais com os pontos complexos de esquemas afins e colar as cartas. Isso ainda não fornece `ConstrucoesHodge.an` para variedades projetivas, a decomposição de Hodge, a classe de ciclo nem o teorema de Lefschetz. O módulo não é importado por `FinalRootClayBeal` e não certifica o alvo.

Se o objetivo for somente verificar a composição existente, o alvo direcionado é `lake build ATK.FinalRootClayBeal`, usando o cache da Mathlib da revisão fixada; não se precisa deste módulo para compilar a composição.

## Pontos e anel de coordenadas

[HodgeAffinePoints.lean](HodgeAffinePoints.lean) identifica pontos definidos por equações complexas com os homomorfismos de `ℂ`-álgebras do anel de coordenadas a `ℂ`. A continuidade para dentro da carta equivale à continuidade das avaliações de todas as funções do anel. Um isomorfismo entre anéis de coordenadas, portanto, induz um homeomorfismo entre as cartas; não é preciso escolher os mesmos geradores ou as mesmas coordenadas.

O Lean verificou as três declarações [auditadas aqui](HodgeAffinePoints.audit.txt). Para reproduzir na raiz de `atk-kernel`: `lake build ATK.MathlibBridge.HodgeAffinePoints`. Ainda faltam o transporte para morfismos e localizações de esquemas e a colagem global; não há prova nova da conjectura.
