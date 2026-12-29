import ATK.VetorEstrutural
import ATK.RiemannConcrete
import ATK.NecessidadeRH

/-!
# Vetor estrutural do defeito de Báez-Duarte (linha RH, obrigação O1)

O defeito original é `D_N = inf_c ‖χ − Σ_{k≤N} c_k ρ_k‖²` (`ATK.Conditional.Riemann.DN`). Cada
componente do vetor vem de um teorema que já está no kernel, ou fica `indeterminada`:

| componente | conteúdo | fonte |
|---|---|---|
| `v` (`alvo`) | `D_N → 0` | indeterminada (é a RH) |
| `D` | `[0, 1]` | `DN_nonneg`, `DN_le_one` |
| `C` | real | — |
| `S` | `0 ≤ D_N` | `DN_nonneg` |
| `O` | `0 < D_N` | indeterminada (não provado no kernel) |
| `L`, `U` | `0`, `1` | `DN_nonneg`, `DN_le_one` |
| `M` | não aplicável (zero de limite de sequência) | — |
| `R` | `D_N → D_∞ = inf_N D_N` | `DN_tendsto_iInf` |
| `Λ` | `Estado7.indeterminado` | zero ou finito é a RH |
| `K` | ínfimo sobre `N` geradores, decrescente | `DN_antitone` |
| `I` | `0 ≤ D_N ≤ 1` para todo `N` | `DN_nonneg`, `DN_le_one` |
| `E` | `RiemannHypothesis`, indeterminada | correspondência `rh_iff_DN` |

`E` é ligado ao enunciado original pela equivalência demonstrada `ATK.NecessidadeRH.rh_iff_DN`.
Nada aqui resolve a RH.
-/

open Filter Topology

namespace ATK.VetorEstruturalRH

open ATK.VetorEstrutural ATK.IndeterminacyStates ATK.Conditional.Riemann ATK.RiemannConcrete

/-- Vetor terminal do defeito `D_N` de Báez-Duarte ao longo de `atTop`. -/
noncomputable def vetorDN : VetorTerminal DN atTop where
  alvo := .indeterminada
  D := Set.Icc 0 1
  dominio := .provada (Eventually.of_forall fun N => ⟨DN_nonneg N, DN_le_one N⟩)
  C := ATK.VetorEstrutural.Classe.real
  sinal := .provada (Eventually.of_forall fun N => DN_nonneg N)
  orientacao := .indeterminada
  L := 0
  cotaInferior := .provada (Eventually.of_forall fun N => DN_nonneg N)
  U := 1
  cotaSuperior := .provada (Eventually.of_forall fun N => DN_le_one N)
  M := { descricao := "não aplicável: zero de limite de sequência, sem multiplicidade analítica",
         enunciado := True,
         evidencia := .provada trivial }
  R := { descricao := "resíduo D_∞ = inf_N D_N; D_N converge a ele",
         enunciado := Tendsto DN atTop (𝓝 (⨅ N, DN N)),
         evidencia := .provada DN_tendsto_iInf }
  comportamento := Estado7.indeterminado
  comporta := True.intro
  K := { descricao := "ínfimo sobre combinações de N geradores ρ_k; decrescente em N",
         enunciado := Antitone DN,
         evidencia := .provada DN_antitone }
  I := { descricao := "0 ≤ D_N ≤ 1 para todo N",
         enunciado := ∀ N, 0 ≤ DN N ∧ DN N ≤ 1,
         evidencia := .provada fun N => ⟨DN_nonneg N, DN_le_one N⟩ }
  original := RiemannHypothesis
  correspondencia := ATK.NecessidadeRH.rh_iff_DN
  E := .indeterminada

/-- A certificação terminal da RH por este vetor é exatamente a anulação do defeito original. -/
theorem certifica_iff : RiemannHypothesis ↔ Tendsto DN atTop (𝓝 0) :=
  vetorDN.correspondencia

end ATK.VetorEstruturalRH
