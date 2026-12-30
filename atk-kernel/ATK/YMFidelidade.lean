import ATK.YMOficial
import ATK.F1YM

/-!
# Fidelidade de L5 (Yang–Mills)

`ATK.Termos.Ligacoes.L5 = YMModel.{0, 0, 0}` é uma interface: os seus predicados (`OSAxioms`,
`ClusterRate`, `IsQuantumYM`, `GapAtLeast`) são campos livres. No modelo do vácuo
(`ATK.F1YM.modeloVacuo`) todos são `True`, e as duas obrigações de Yang–Mills
(`OSReconstruction`, `ConstructiveYM4DQ`) e o enunciado `ClayYMQ` valem trivialmente
(`ATK.F1YM.vale_no_vacuo`). Sem um critério, os livros W09 e W10 não têm enunciado fixo.

Critério, no formato de `L1_fiel` (NS) e `FielL2` (P vs NP): o enunciado do modelo é exatamente o
núcleo oficial do Clay, `ATK.YMOficial.YMNucleo`: para toda álgebra de calibre compacta simples,
uma teoria de Wightman em `ℝ⁴` (`ATK.L5Base.Wightman`), não gaussiana, com lacuna de massa `Δ > 0`.
É o que `ATK.EnunciadosOficiais.ym_nucleo` extrai do enunciado do Clay; a correspondência com
Yang–Mills clássico continua sendo o parâmetro `Correspondencia`, porque o texto não a define.

* `nucleo_de_fiel`: num modelo fiel, as duas obrigações dão o enunciado oficial.
* `fiel_vacuo_iff`: o modelo do vácuo só é fiel se o enunciado oficial já estiver provado; logo não
  preenche W09/W10.
-/

namespace ATK.YMFidelidade

open ATK.Conditional.YangMills

/-- **Fidelidade de L5**: o enunciado `ClayYMQ Y` do modelo é o núcleo oficial do Clay. -/
abbrev FielL5 (Y : YMModel.{0, 0, 0}) : Prop :=
  ClayYMQ Y ↔ ATK.YMOficial.YMNucleo

/-- Num modelo fiel, a ponte OS e a construção 4D dão o enunciado oficial de Yang–Mills. -/
theorem nucleo_de_fiel {Y : YMModel.{0, 0, 0}} (hF : FielL5 Y)
    (hB : OSReconstruction Y) (hO : ConstructiveYM4DQ Y) : ATK.YMOficial.YMNucleo :=
  Iff.mp hF (ym_conditional hB hO)

/-- O modelo do vácuo é fiel exatamente quando o enunciado oficial já está provado. -/
theorem fiel_vacuo_iff : FielL5 ATK.F1YM.modeloVacuo ↔ ATK.YMOficial.YMNucleo :=
  Iff.intro (fun h => Iff.mp h ATK.F1YM.vale_no_vacuo.2.2)
    (fun h => Iff.intro (fun _ => h) (fun _ => ATK.F1YM.vale_no_vacuo.2.2))

end ATK.YMFidelidade

#print axioms ATK.YMFidelidade.nucleo_de_fiel
#print axioms ATK.YMFidelidade.fiel_vacuo_iff
