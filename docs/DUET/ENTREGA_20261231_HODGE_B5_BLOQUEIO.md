# Entrega 31/12 — Hodge B5 fiel: especificação e bloqueio mínimo

Prompt usado (cronograma do usuário, 31/12 20:21): "Hoje: especificação fiel Hodge B5. Enunciado +
axiomas + o que falta. Sem provar ainda."

## [1] Enunciado exato (forma do kernel)

`YM`/`Hodge` usam um `HodgeModel` abstrato (`ATK/Conditional/Hodge.lean`):

    def KnownCases (M : HodgeModel) : Prop :=
      ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
        (p ≤ 1 ∨ M.dim X ≤ p + 1) → M.IsHodge α → M.IsAlgebraic α

B5 = `Termos.Hodge.ponteB5 H = KnownCases H`. Para um modelo **fiel** os campos têm de ser:

| Campo | Objeto fiel | No Mathlib do pino (56a0058)? |
|---|---|---|
| `Variety`, `SmoothProjective` | esquema X sobre ℂ, liso e projetivo | parcial: `Scheme`, `Morphisms/Smooth`, `Morphisms/Proper`, `ProjectiveSpectrum`; sem predicado "variedade projetiva lisa sobre ℂ" pronto |
| `dim` | dimensão de X | parcial (dimensão de Krull existe; sem API para variedades) |
| `Class X p` | H^{2p}(X(ℂ), ℚ) | **não**: há `singularHomologyFunctor`, mas sem cohomologia singular com produto, sem X(ℂ) como espaço topológico (analítico) de um esquema |
| `IsHodge α` | α de tipo (p,p) na decomposição de Hodge | **não**: sem de Rham complexo, sem decomposição de Hodge, sem Kähler |
| `IsAlgebraic α` | α combinação ℚ-linear de classes de ciclos | **não**: há `AlgebraicGeometry.AlgebraicCycle` (grupo livre), mas sem mapa de classe de ciclo para a cohomologia |

## [7] Bloqueio mínimo

B5 fiel = Lefschetz (1,1) para p ≤ 1 e Lefschetz duro + (1,1) para p ≥ dim X − 1. As duas provas
precisam de: (a) X(ℂ) como variedade complexa compacta a partir do esquema; (b) cohomologia singular
H^*(−,ℚ) com produto e dualidade de Poincaré; (c) decomposição de Hodge para Kähler compacta;
(d) mapa de classe de ciclo; (e) sequência exponencial e GAGA (para (1,1)). Nenhum de (a)–(e) existe
no pino. Qualquer `HodgeModel` construído hoje teria esses campos como dados livres: seria axioma
disfarçado, vetado.

Tentativas anteriores no kernel com o mesmo diagnóstico: `ATK/PonteHodgeRestante.lean`,
`ATK/HodgeB5TransportAdapter.lean`. Pela regra de 2 tentativas, a rota fica trocada. Estado: INDETERMINADO.

## Auto-auditoria
axioma fora do padrão: não se aplica (nada formalizado) · conclusão como premissa: não ·
lema não provado: não se aplica · duplicata: não (documenta o bloqueio já registrado) · ciclo: não se aplica.
