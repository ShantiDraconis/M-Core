/-
ATK — Fechamento flexível: qualquer rota suficiente fecha a linha.

`fechada_iff`: "existe rota com premissa provada" é logicamente o mesmo que o enunciado.
Logo a flexibilidade não relaxa nem endurece nada; ela organiza as premissas suficientes.
Cada rota abaixo reutiliza teoremas já existentes no kernel. Nenhuma premissa é provada aqui.
-/
import ATK.EnunciadosOficiais
import ATK.NecessidadeRH
import ATK.ObrigacoesMinimas
import ATK.PemPpoly
import ATK.NSCriterio

open Filter Topology

namespace ATK.Rotas

structure Rota (C : Prop) where
  premissa : Prop
  basta : premissa → C

def Fechada (C : Prop) : Prop := ∃ r : Rota C, r.premissa

theorem fechada_iff (C : Prop) : Fechada C ↔ C :=
  ⟨fun ⟨r, h⟩ => r.basta h, fun h => ⟨⟨C, id⟩, h⟩⟩

def Rota.ou {C : Prop} (r s : Rota C) : Rota C :=
  ⟨r.premissa ∨ s.premissa, fun h => h.elim r.basta s.basta⟩

/-- Uma rota refutada pode ser arquivada sem tocar nas outras nem no enunciado. -/
theorem arquiva {C : Prop} (r s : Rota C) (h : ¬ r.premissa) :
    (r.ou s).premissa ↔ s.premissa :=
  ⟨fun x => x.elim (fun a => absurd a h) id, Or.inr⟩

noncomputable def rh_DN : Rota RiemannHypothesis :=
  ⟨Tendsto ATK.Conditional.Riemann.DN atTop (𝓝 0), ATK.NecessidadeRH.rh_iff_DN.mpr⟩

def beal_residual : Rota ATK.Conditional.Beal.BealConjectureQ :=
  ⟨ATK.BealFermatDescent.ExclusaoResidualDescida,
    ATK.ObrigacoesMinimas.beal_obrigacao_iff.mp⟩

def ns_enstrofia :
    Rota (ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS) :=
  ⟨ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS,
    fun h => ATK.Conditional.NavierStokes.ns_conditional ATK.NSCriterio.criterio h⟩

def pnp_circuitos : Rota ATK.LigacaoPNP.PneNPQ :=
  ⟨ATK.AtaquePvsNP.NPnaoEmPpoly, ATK.PemPpoly.p_ne_np_de_naoPpoly⟩

def hodge_meio (C : ATK.HodgeOficial.ConstrucoesHodge) : Rota (ATK.HodgeOficial.HodgeOficial C) :=
  ⟨ATK.Conditional.Hodge.KnownCases (ATK.HodgeOficial.modelo C) ∧
      ATK.Conditional.Hodge.MiddleCodimensionQ (ATK.HodgeOficial.modelo C),
    fun h => (ATK.HodgeOficial.hodgeOficial_iff_modelo C).mpr
      (ATK.Conditional.Hodge.hodge_conditional h.1 h.2)⟩

noncomputable def bsd_posto_alto :
    Rota (ATK.Conditional.BSD.BSDFull ATK.BSDRefinada.modeloCompleto) :=
  ⟨ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto ∧
      ATK.Conditional.BSD.RankOpenQ ATK.BSDRefinada.modeloCompleto ∧
      ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto,
    fun h => ATK.Conditional.BSD.bsd_conditional h.1 h.2.1 h.2.2⟩

end ATK.Rotas

#print axioms ATK.Rotas.fechada_iff
#print axioms ATK.Rotas.arquiva
#print axioms ATK.Rotas.rh_DN
#print axioms ATK.Rotas.beal_residual
#print axioms ATK.Rotas.ns_enstrofia
#print axioms ATK.Rotas.pnp_circuitos
#print axioms ATK.Rotas.hodge_meio
#print axioms ATK.Rotas.bsd_posto_alto
