# Produtores O1 e O1m (linha RH): análise, testes e estado de certificação — 08/12/2026

`Q_N = D_N log(N + 2)`. O1 (`UniformLogBound`) é `sup_N Q_N < ∞`; O1m é `D_N → 0` (⟺ RH).
Ambos seguem **OPEN_MATH**. Nada abaixo muda isso.

## Estado de cada resultado

| Resultado | Onde | Estado |
|---|---|---|
| O1 ⟺ `Q_N` limitada | `ProdutorO1.uniformLogBound_iff` | escrito, **não compilado** |
| Toda constante de O1 é `> 0,9428`; O1 com `K ≤ 0,9428` é falsa (contraexemplo `N = 1`) | `ProdutorO1.K_gt`, `O1_falha` | escrito, **não compilado** |
| `Q_N ≤ Q₁` para `N ≤ 23` (constante ótima na janela = `D₁ log 3`) | `ProdutorO1.Q_le_Q_um_ate_23`, `isGreatest_ate_23` | escrito, **não compilado** |
| `Q_N ≤ Q₁` para `N + 2 ≤ 2¹⁶⁵`, sob `CertD3` e `CertD256` | `ProdutorO1.Q_le_Q_um_cert`, `isGreatest_cert` | escrito, **não compilado**; condicional |
| Sem RH, `Q_N → ∞` | `ProdutorO1Burnol.Q_tende_infinito_de_naoRH` | escrito, **não compilado** |
| Sob `PisoBurnol`, `Q_N ≥ C₀ − ε` eventualmente | `ProdutorO1Burnol.piso_Q` | escrito, **não compilado**; condicional |
| Sob `PisoBurnol` e `CertD256`, `Q` não é decrescente em `[256, ∞)` | `ProdutorO1Burnol.nao_antitona_256` | escrito, **não compilado**; condicional |
| `D₃ ≤ 0,0939` | `numerics/produtores_O1.py`, parte B | certificado externo (frações exatas), módulo Vasyunin |
| `D₁, D₂, D₃` em forma fechada = CSV de 45 dígitos (`|dif| < 10⁻⁴³`) | parte A | teste numérico |

Hipóteses nomeadas (nenhuma é axioma do kernel):

- `CertD3 : DN 3 ≤ 939/10⁴`: certificado da parte B, folga `5,7·10⁻⁵`. Usa só as cotas que o kernel já prova
  para `γ, π, log 2, log 3, log π`. Depende da fórmula de Vasyunin para `G₁₃ = 2g/3 − log 3/3 + π/(18√3)` e
  `G₂₃ = 5g/12 + (log 2 − log 3)/12 − π/(36√3)` (`g = log 2π − γ`), conferida por integração direta em
  `verify_vasyunin.py`.
- `CertD256 : DN 256 ≤ 823372/10⁸`: o certificado de `pesquisa/rodada3/certificado_D256` (já usado por
  `ContracaoDN.cert_Dinf_numerico` e `BarreiraZero.regiao_livre_D256`).
- `PisoBurnol`: Burnol, *Adv. Math.* 170 (2002), Teorema 1.3, `liminf D_N log N ≥ Σ_ρ m(ρ)²/|ρ|²`, na forma
  mais fraca com multiplicidade. Teorema publicado, não formalizado.

## Análise

1. **A constante de O1.** `Q₁ = D₁ log 3 = 0,94284230594617…`. Como O1 exige `Q_N ≤ K` para todo `N`, `K ≥ Q₁`.
   Nos dados (`N ≤ 1500`), o máximo de `Q_N` é `Q₁`. O kernel cobre `N ≤ 23` sem hipóteses. Com `CertD3` e `CertD256`,
   cobre `N + 2 ≤ 2¹⁶⁵ ≈ 4,7·10⁴⁹`. Este é o limite pedido na rodada anterior (`N* ≈ 5,4·10⁴⁹` com o valor exato
   de `D₂₅₆`; `2¹⁶⁵` é a potência de 2 que cabe com folga). Acima disso, um teto constante de `D_N` vezes
   `log(N + 2)` cresce sem limite: é preciso um teto que decaia como `1/log N`, ou seja, o próprio O1.
2. **O piso `C₀`.** Sem RH, `D_N ≥ D_∞ > 0` e `Q_N → ∞`. Com RH, Burnol dá `liminf Q_N ≥ Σ m²/|ρ|² ≥ C₀ =
   2 + γ − log 4π ≈ 0,0461914` (`LiUm.soma_inv_quad_ge`). Nos dois casos, `Q_N` acaba acima de `C₀ − ε`.
3. **Contraexemplos nos dados** (`N ≤ 1500`, 45 dígitos):
   - `Q_N` não é decrescente: 1009 subidas `Q_{N+1} > Q_N` em `1..1499`, a primeira em `N = 5`;
   - `Q_N < C₀` já em `N = 42`. O mínimo é `Q₆₉₅ = 0,0442079`, 4,3% abaixo de `C₀`. Mesmo assim, `Q₁₂₈ = 0,04701 > C₀`;
   - pelo item 2, a tendência de queda de `Q_N` entre 256 e 8000 (`0,04572 → 0,04556`) **tem de se inverter**.
     Isto contradiz a leitura de que `Q_N` "converge por cima" ou é monótona;
   - `D_{2N}/D_N` chega a `0,9353` (`N = 697`): nenhuma contração uniforme `q < 1`, de acordo com
     `BDSemPotencia.contracao_impossivel_incond`;
   - `D_{N+1} < D_N` em todos os `N < 1500` (decrescimento estrito, sem empate).

## Por que nada foi integrado ao `main`

- **CI:** todo workflow do repositório termina com `startup_failure` desde 08/12 15:08 UTC, inclusive o
  `atk-kernel.yml` sem alterações em outros branches. Os jobs nem começam. A API pública não mostra a causa,
  e o problema parece estar na conta, não no código.
- **Local:** o cache da Mathlib (`cache.mathlib.org`) está fora da allowlist desta sessão. Sem ele, compilar
  `ATK.Cert.Intervalo`, que importa a Mathlib inteira, exigiria compilar 8 530 arquivos em 2 núcleos.

Regra seguida: só entra no `main` o que passou no kernel com `[propext, Classical.choice, Quot.sound]`.

## Reprodução

```
python3 atk-kernel/numerics/produtores_O1.py        # 19 verificações, "TUDO OK"
lake build ATK.ProdutorO1 ATK.ProdutorO1Burnol      # quando houver cache ou CI
lake env lean ATK/ProdutorO1.lean                   # #print axioms ao final de cada arquivo
```

O workflow `.github/workflows/atk-produtores-modulos.yml` compila só os módulos alterados em relação ao
`main` e audita os axiomas. Os branches `produtores/**` ficam fora de `atk-kernel.yml` e `proof-inventory.yml`.
