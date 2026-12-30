import ATK.Termos
import ATK.LeisDependencia

/-!
# Duais entre raízes do registro (28/12/2026)

Par RH 972/988: a raiz 988 (`ATK.Termos.RH.refutacao`, também no atk-math-core-public em
`ffc111a3ad`) é por definição `¬ RiemannHypothesis`, e a raiz 972 é `RiemannHypothesis`.
As duas são uma bifurcação, não duas perguntas. Nada aqui prova ou refuta RH.

O par Beal 930/740 (`BealConjectureQ ↔ ¬ Nonempty T6PrimitiveSolution`) é o teorema
`MCore.T6_beal_iff_frontier` do atk-beal-public (`d8be6fb777`), reproduzido à parte no pino;
os tipos são do repositório de origem, por isso o termo não está neste módulo.
-/

namespace ATK.DuaisRaizes

/-- 988 é literalmente a negação de 972. -/
theorem rh_refutacao_iff : ATK.Termos.RH.refutacao ↔ ¬ RiemannHypothesis := Iff.rfl

/-- 972 e 988 formam uma bifurcação. -/
theorem rh_bifurcacao : RiemannHypothesis ∨ ATK.Termos.RH.refutacao := Classical.em _

/-- Provar 972 refuta 988, e vice-versa. -/
theorem rh_exclusao (h : RiemannHypothesis) (hr : ATK.Termos.RH.refutacao) : False := hr h

end ATK.DuaisRaizes
