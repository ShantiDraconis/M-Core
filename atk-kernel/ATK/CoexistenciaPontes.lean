import ATK.Coexistencia
import ATK.Conditional.Riemann
import ATK.Conditional.NavierStokes
import ATK.Conditional.YangMills
import ATK.Conditional.Hodge
import ATK.Conditional.BSD
import ATK.Conditional.PvsNP
import ATK.Conditional.Beal

/-!
# Os sete 𝔆ᵢ ligados às definições que já estão no M-Core

Cada `Oᵢ` é o espaço de obstruções do enunciado já formalizado em `ATK.Conditional.*`, e cada
`prova_iff` mostra que a polaridade de prova (`Oᵢ = ∅`) é exatamente esse enunciado. A fidelidade de `Oᵢ`
ao objeto matemático do texto (forma quadrática Q(p), enstrofia, Δ, coker(cl), R₁ e R₂, 𝒫_SAT, 𝓑) é uma
obrigação separada, registrada em registro/COEXISTENCIA.json; nada aqui resolve um problema.

* NS e YM: `deForall` sobre os objetos admissíveis (dados iniciais; grupos compactos simples).
* Beal: o conjunto concreto 𝓑 de `ATK.Coexistencia`, igual à forma gcd de `GCDLowerBound`.
* RH, Hodge, BSD, P vs NP: `deEnunciado` (o espaço concreto ainda não está em Lean).
-/

namespace ATK.Coexistencia.Pontes

open ATK.Coexistencia

/-- RH: enunciado oficial da Mathlib. Q(p) e R_RH do texto ainda não estão formalizados. -/
def rh : Coexistencia.{0} := deEnunciado RiemannHypothesis

theorem rh_prova_iff : Prova rh ↔ RiemannHypothesis := prova_deEnunciado_iff _

section NS
open ATK.Conditional.NavierStokes
universe u

/-- NS: E = dados admissíveis; O = os que não têm solução suave global (explosão). -/
def ns (M : NSModel.{u}) : Coexistencia.{u} := deForall M.Admissible M.GlobalSmooth

theorem ns_prova_iff (M : NSModel.{u}) : Prova (ns M) ↔ ClayStatementA M :=
  prova_deForall_iff _ _

end NS

section YM
open ATK.Conditional.YangMills
universe u v w

/-- YM: E = grupos compactos simples; O = os sem teoria quântica com lacuna Δ > 0. -/
def ym (M : YMModel.{u, v, w}) : Coexistencia.{u} :=
  deForall M.CompactSimple (fun G => ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ)

theorem ym_prova_iff (M : YMModel.{u, v, w}) : Prova (ym M) ↔ ClayYMQ M :=
  (prova_deForall_iff _ _).trans (clayYM_iff_classical M).symm

end YM

section Hodge
open ATK.Conditional.Hodge
universe u v

def hodge (M : HodgeModel.{u, v}) : Coexistencia.{0} := deEnunciado (HodgeConjectureQ M)

theorem hodge_prova_iff (M : HodgeModel.{u, v}) : Prova (hodge M) ↔ HodgeConjectureQ M :=
  prova_deEnunciado_iff _

end Hodge

section BSD
open ATK.Conditional.BSD
universe u

def bsd (M : BSDModel.{u}) : Coexistencia.{0} := deEnunciado (BSDFull M)

theorem bsd_prova_iff (M : BSDModel.{u}) : Prova (bsd M) ↔ BSDFull M := prova_deEnunciado_iff _

end BSD

section PvsNP
open ATK.Conditional.PvsNP
universe u

/-- Polaridade de prova = separação P ≠ NP (𝒫_SAT = ∅ no texto). -/
def pnp (M : ComplexityModel.{u}) : Coexistencia.{0} := deEnunciado (PneNPQ M)

theorem pnp_prova_iff (M : ComplexityModel.{u}) : Prova (pnp M) ↔ PneNPQ M := prova_deEnunciado_iff _

end PvsNP

section Beal
open ATK.Conditional.Beal

/-- Beal: 𝓑 = ∅ é a forma gcd e, por `beal_iff_gcdLowerBound`, o enunciado com primos. -/
theorem beal_prova_iff_gcd : Prova beal ↔ GCDLowerBound := beal_prova_iff

theorem beal_prova_iff_oficial : Prova beal ↔ BealConjectureQ :=
  beal_prova_iff_gcd.trans beal_iff_gcdLowerBound.symm

end Beal

end ATK.Coexistencia.Pontes

#print axioms ATK.Coexistencia.Pontes.rh_prova_iff
#print axioms ATK.Coexistencia.Pontes.ns_prova_iff
#print axioms ATK.Coexistencia.Pontes.ym_prova_iff
#print axioms ATK.Coexistencia.Pontes.hodge_prova_iff
#print axioms ATK.Coexistencia.Pontes.bsd_prova_iff
#print axioms ATK.Coexistencia.Pontes.pnp_prova_iff
#print axioms ATK.Coexistencia.Pontes.beal_prova_iff_gcd
#print axioms ATK.Coexistencia.Pontes.beal_prova_iff_oficial
