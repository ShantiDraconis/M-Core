# Obrigações exatas segundo o kernel (29/12/2026)

Gerado do oráculo reverso e das definições finais em `atk-kernel/ATK`, sobre a `main` `50f2bd34`.

cada obrigação é um tipo Lean T. Fecha por prova: o kernel aceita um termo de T (VERIFIED). Fecha por refutação: aceita um termo de ¬T (REFUTED). Os dois juntos seriam inconsistência do kernel, não fechamento. Os campos sobre modelos só valem para o enunciado clássico se a fidelidade do modelo estiver provada.

| Campo | Estado | Definição final | Fecha por prova | Fecha por refutação | Fidelidade ao enunciado clássico |
|---|---|---|---|---|---|
| `rh` (O1) | OPEN_MATH | `ZeroFora` | termo de RH.produtor: IsEmpty ZeroFora: nenhum zero não trivial ρ com Re ρ ≠ 1/2 | termo de ¬(RH.produtor): um zero não trivial explícito com Re ρ ≠ 1/2 (Nonempty ZeroFora) | mostrada: ClosedMathReal.lacuna_rh_iff |
| `beal` (O2) | OPEN_MATH | `ExclusaoResidualDescida` | termo de Beal.produtor: nenhuma solução coprima no resíduo que sobra das descidas certificadas | termo de ¬(Beal.produtor): uma sêxtupla (a,b,c,x,y,z) explícita no resíduo; verificável por cálculo | mostrada: ClosedMathReal.lacuna_beal_iff |
| `nsB3` (B3) | VERIFIED | `EnstrophyBlowupCriterion` | já provado | não se aplica | mostrada para modeloNS: LigacaoNS.clayA_iff |
| `nsO3` (O3) | OPEN_MATH | `EnstrophyAPrioriBound` | termo de NS.produtorO3 ATK.LigacaoNS.modeloNS: cota da enstrofia em todo [0,T) de toda solução suave em modeloNS | termo de ¬(NS.produtorO3 ATK.LigacaoNS.modeloNS): um dado admissível e T com enstrofia ilimitada em [0,T) | mostrada para modeloNS: LigacaoNS.clayA_iff (junto com B3) |
| `pnp` (O4) | OPEN_MATH | `SATNotInP` | termo de PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT: SAT ∉ P em modeloPNP | termo de ¬(PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT): SAT ∈ P em modeloPNP: um decisor polinomial explícito | mostrada: ModeloPNP.fiel e ClosedMathReal.lacuna_pnp_iff |
| `modularidade` (Mod) | PROOF_REQUIRED | `Modularidade` | termo de ATK.LigacaoBSD.Modularidade: continuação de L(E,s) com ordem finita em 1, para toda E/ℚ elíptica | termo de ¬(ATK.LigacaoBSD.Modularidade): uma E/ℚ elíptica sem tal continuação (contradiz BCDT; não esperado) | enunciado já sobre objetos da Mathlib |
| `mordellWeil` (MW) | VERIFIED | `MordellWeil` | já provado | não se aplica | enunciado já sobre objetos da Mathlib |
| `bsdB6` (B6) | PROOF_REQUIRED | `GrossZagierKolyvagin` | termo de BSD.ponteB6 ATK.BSDRefinada.modeloCompleto: posto = posto analítico quando o analítico é ≤ 1, em modeloCompleto | termo de ¬(BSD.ponteB6 ATK.BSDRefinada.modeloCompleto): uma curva com posto analítico ≤ 1 e posto diferente (contradiz GZK; não esperado) | mostrada sob Modularidade: BSDRefinada.bsdFull_iff_proved |
| `bsdO6` (O6) | OPEN_MATH | `RankOpen` | termo de BSD.produtorO6 ATK.BSDRefinada.modeloCompleto: posto = posto analítico quando o analítico é ≥ 2, em modeloCompleto | termo de ¬(BSD.produtorO6 ATK.BSDRefinada.modeloCompleto): uma curva com posto analítico ≥ 2 e posto diferente | mostrada sob Modularidade: BSDRefinada.bsdFull_iff_proved |
| `bsdO7` (O7) | OPEN_MATH | `RefinedOpen` | termo de BSD.produtorO7 ATK.BSDRefinada.modeloCompleto: fórmula refinada para toda curva de modeloCompleto | termo de ¬(BSD.produtorO7 ATK.BSDRefinada.modeloCompleto): uma curva em que a fórmula refinada falha | mostrada sob Modularidade: BSDRefinada.bsdFull_iff_proved |
| `hodgeB5` (B5) | PROOF_REQUIRED | `KnownCases` | termo de Hodge.ponteB5 H: classes de Hodge algébricas para p ≤ 1 ou dim X ≤ p+1, no modelo H | termo de ¬(Hodge.ponteB5 H): uma classe de Hodge não algébrica nesses p, no modelo H | NÃO mostrada: H é parâmetro livre de closedMath_real |
| `hodgeO5` (O5) | OPEN_MATH | `MiddleCodimension` | termo de Hodge.produtorO5 H: classes de Hodge algébricas para 2 ≤ p ≤ dim X − 2, no modelo H | termo de ¬(Hodge.produtorO5 H): uma classe de Hodge não algébrica nesse intervalo, no modelo H | NÃO mostrada: H é parâmetro livre de closedMath_real |
| `ymB7` (B7) | PROOF_REQUIRED | `OSReconstruction` | termo de YM.ponteB7 Y: axiomas OS ⇒ teoria quântica de YM com lacuna ≥ taxa de clustering, no modelo Y | termo de ¬(YM.ponteB7 Y): uma medida OS cuja reconstrução viola isso, no modelo Y | NÃO mostrada: Y é parâmetro livre de closedMath_real |
| `ymO8` (O8) | OPEN_MATH | `ConstructiveYM4D` | termo de YM.produtorO8 Y: para todo G compacto simples, uma medida OS com clustering exponencial, no modelo Y | termo de ¬(YM.produtorO8 Y): um G compacto simples sem tal medida, no modelo Y | NÃO mostrada: Y é parâmetro livre de closedMath_real |

## Obrigações de fidelidade (fora dos 14 campos)

### F_H: Fidelidade do modelo de Hodge — PARAMETER_UNRESOLVED

- **Valor exigido:** um H : HodgeModel em que SmoothProjective, Class X p, IsHodge e IsAlgebraic são as variedades projetivas lisas complexas, H^{2p}(X,ℚ), a condição (p,p) e a imagem do mapa de classes de ciclo, com um teorema HodgeConjecture H ↔ enunciado clássico
- **Por quê:** closedMath_real vale para qualquer H; um H trivial (toda classe algébrica) fecharia hodgeB5 e hodgeO5 sem matemática. Os campos só têm sentido para H fiel
- **Falta na Mathlib:** cohomologia de Hodge e mapa de classes de ciclo (ver PLANO_FORMALIZACAO_PUBLICADOS_20261228)

### F_Y: Fidelidade do modelo de Yang–Mills — PARAMETER_UNRESOLVED

- **Valor exigido:** um Y : YMModel cujos OSAxioms, reconstruct, IsQuantumYM, ClusterRate e GapAtLeast são os de Osterwalder–Schrader e Wightman em ℝ⁴, com um teorema ClayYM Y ↔ enunciado de Jaffe–Witten
- **Por quê:** mesmo motivo: Y é parâmetro livre; um Y trivial fecharia ymB7 e ymO8
- **Falta na Mathlib:** medidas em espaços de conexões, axiomas OS, reconstrução

## Definições finais (Lean, como estão no kernel)

### `rh` — `atk-kernel/ATK/ForaDaLinha.lean:34`

```lean
def ZeroFora : Type := {ρ : ℂ // ρ ∈ Z ∧ ρ.re ≠ 1 / 2}
```

### `beal` — `atk-kernel/ATK/BealFermatDescent.lean:57`

```lean
def ExclusaoResidualDescida : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) → ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z
```

### `nsB3` — `atk-kernel/ATK/Conditional/NavierStokes.lean:46`

```lean
def EnstrophyBlowupCriterion (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ¬ M.GlobalSmooth u₀ →
    ∃ T : ℝ, 0 < T ∧ M.SmoothOn u₀ T ∧ ∀ B : ℝ, ∃ t ∈ Set.Ico 0 T, B < M.enstrophy u₀ t
```

### `nsO3` — `atk-kernel/ATK/Conditional/NavierStokes.lean:51`

```lean
def EnstrophyAPrioriBound (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T →
    ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, M.enstrophy u₀ t ≤ B
```

### `pnp` — `atk-kernel/ATK/Conditional/PvsNP.lean:44`

```lean
def SATNotInP (M : ComplexityModel.{u}) (SAT : M.Lang) : Prop :=
  SAT ∉ M.P
```

### `modularidade` — `atk-kernel/ATK/LigacaoBSD.lean:85`

```lean
def Modularidade : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ F : ℂ → ℂ, Continuacao E F ∧ analyticOrderAt F 1 ≠ ⊤
```

### `mordellWeil` — `atk-kernel/ATK/LigacaoBSD.lean:89`

```lean
def MordellWeil : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → postoMW E ≠ ⊤
```

### `bsdB6` — `atk-kernel/ATK/Conditional/BSD.lean:46`

```lean
def GrossZagierKolyvagin (M : BSDModel.{u}) : Prop :=
  ∀ E, M.analyticRank E ≤ 1 → M.rank E = M.analyticRank E
```

### `bsdO6` — `atk-kernel/ATK/Conditional/BSD.lean:50`

```lean
def RankOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → M.rank E = M.analyticRank E
```

### `bsdO7` — `atk-kernel/ATK/Conditional/BSD.lean:54`

```lean
def RefinedOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, M.RefinedFormula E
```

### `hodgeB5` — `atk-kernel/ATK/Conditional/Hodge.lean:41`

```lean
def KnownCases (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    (p ≤ 1 ∨ M.dim X ≤ p + 1) → M.IsHodge α → M.IsAlgebraic α
```

### `hodgeO5` — `atk-kernel/ATK/Conditional/Hodge.lean:46`

```lean
def MiddleCodimension (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    2 ≤ p → p + 2 ≤ M.dim X → M.IsHodge α → M.IsAlgebraic α
```

### `ymB7` — `atk-kernel/ATK/Conditional/YangMills.lean:47`

```lean
def OSReconstruction (M : YMModel.{u, v, w}) : Prop :=
  ∀ G μ, M.OSAxioms G μ →
    M.IsQuantumYM G (M.reconstruct μ) ∧ ∀ m, M.ClusterRate μ m → M.GapAtLeast (M.reconstruct μ) m
```

### `ymO8` — `atk-kernel/ATK/Conditional/YangMills.lean:52`

```lean
def ConstructiveYM4D (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ M.ClusterRate μ m
```

