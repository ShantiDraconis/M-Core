# SGD · primeiro motor de gênese funcionando de ponta a ponta (31/12/2026)

Ciclo 𝒦ₙ₊₁ = 𝒦ₙ ∪ 𝔠(𝔊(𝒦ₙ, 𝒫ₙ)) implementado num domínio em que cada etapa é real e certificável
com o Lean core: restrições sobre soluções de aˣ + bʸ = cᶻ (expoentes de 3 a 7), o terreno de Beal.

| motor | implementação |
|---|---|
| gerador 𝔊 | candidatos "p ∣ a·b·c em toda solução", para p ≤ 43, m = p ou p² ≤ 64, 75 assinaturas (x ≤ y) |
| refutador | busca exaustiva de resíduos mod m, todos não divisíveis por p: contraexemplo local registrado |
| demonstrador | `ATK.SGD.filtro_correto` (provado uma vez) + `decide +kernel` sobre os resíduos |
| certificador 𝔠 | `lean` (4.35.0) compila, `leanchecker --fresh` reverifica, `#print axioms` ⊆ {propext, Classical.choice, Quot.sound} |
| integração | `conhecimento.json`; propagação: um teorema conjunto por assinatura (`assinatura_x_y_z`) |

## Resultado

- **Candidatos:** 1.350. **Refutados com contraexemplo:** 1.101.
- **Certificados:** 137 teoremas universais sobre ℕ, mais 25 teoremas de propagação, em `atk-kernel/ATK/SGD/FiltrosBeal.lean` (sha256 `9957db73…`).
- **Verificação:** compilado e aprovado no `leanchecker --fresh` nesta sessão (Lean 4.35.0 core; o arquivo não importa a Mathlib).
- **Exemplos:**
  - (3,3,3): 3, 7 e 13 dividem a·b·c;
  - (4,4,4): 3, 5, 13, 17 e 41;
  - (5,5,5): 5, 11 e 41;
  - (6,6,6): 3, 5, 7, 13, 19 e 43;
  - (7,7,7): 29.
- **p = 2** (paridade) vale nas 75 assinaturas e é trivial.
- **Limite descoberto pelo próprio motor:** 50 das 75 assinaturas, quase todas mistas como (3,4,5) e (3,5,7), não têm nenhum filtro com p ∈ [3, 43]. Nelas os métodos de congruência não restringem nada, e Beal exige matemática global (modularidade, descida). É a próxima lacuna genuína.

## O que isto não é

Os filtros são restrições a contraexemplos, do tipo Sophie Germain. Não provam Beal: congruências não excluem soluções primitivas quando não há obstrução local, e a busca mostra que, para a maioria das assinaturas mistas, não há.

Reproduzir: `LEAN=lean LEANCHECKER=leanchecker LEAN_LIB=<toolchain>/lib/lean python3 -I atk-kernel/mcnf/sgd/motor.py <saida> 43 7`
