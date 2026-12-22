/-
  SPDX-License-Identifier: CC0-1.0
  NAO COMPILADO.

  Completa `ATK.FinalRoot.ns_depende_do_modelo` e `pnp_depende_do_modelo` para as tres
  linhas restantes: em Hodge, BSD e Yang-Mills o enunciado parametrico e verdadeiro num
  modelo e falso noutro. Logo as ligacoes L3, L4 e L5 sao obrigatorias.
  Classificacao: ferramenta. Nao prova nenhum dos problemas.
-/
import ATK.FinalRoot

namespace ObrigacoesParametros

open ATK.Conditional

theorem hodge_depende_do_modelo :
    (∃ M : Hodge.HodgeModel.{0, 0}, Hodge.HodgeConjecture M) ∧
      (∃ M : Hodge.HodgeModel.{0, 0}, ¬ Hodge.HodgeConjecture M) := by
  constructor
  · refine ⟨{ Variety := Unit, SmoothProjective := fun _ => True, dim := fun _ => 0,
              Class := fun _ _ => Unit, IsHodge := fun _ => True,
              IsAlgebraic := fun _ => True }, ?_⟩
    intro _ _ _ _ _
    trivial
  · refine ⟨{ Variety := Unit, SmoothProjective := fun _ => True, dim := fun _ => 0,
              Class := fun _ _ => Unit, IsHodge := fun _ => True,
              IsAlgebraic := fun _ => False }, ?_⟩
    intro h
    exact h () trivial 0 () trivial

theorem bsd_depende_do_modelo :
    (∃ M : BSD.BSDModel.{0}, BSD.BSDFull M) ∧ (∃ M : BSD.BSDModel.{0}, ¬ BSD.BSDFull M) := by
  constructor
  · refine ⟨{ Curve := Unit, rank := fun _ => 0, analyticRank := fun _ => 0,
              RefinedFormula := fun _ => True }, ?_⟩
    exact ⟨fun _ => rfl, fun _ => trivial⟩
  · refine ⟨{ Curve := Unit, rank := fun _ => 0, analyticRank := fun _ => 0,
              RefinedFormula := fun _ => False }, ?_⟩
    intro h
    exact h.2 ()

theorem ym_depende_do_modelo :
    (∃ M : YangMills.YMModel.{0, 0, 0}, YangMills.ClayYM M) ∧
      (∃ M : YangMills.YMModel.{0, 0, 0}, ¬ YangMills.ClayYM M) := by
  constructor
  · refine ⟨{ Group := Unit, CompactSimple := fun _ => True, Euclidean := Unit,
              OSAxioms := fun _ _ => True, ClusterRate := fun _ _ => True, Quantum := Unit,
              reconstruct := fun _ => (), IsQuantumYM := fun _ _ => True,
              GapAtLeast := fun _ _ => True }, ?_⟩
    intro _ _
    exact ⟨(), trivial, 1, one_pos, trivial⟩
  · refine ⟨{ Group := Unit, CompactSimple := fun _ => True, Euclidean := Unit,
              OSAxioms := fun _ _ => True, ClusterRate := fun _ _ => True, Quantum := Unit,
              reconstruct := fun _ => (), IsQuantumYM := fun _ _ => False,
              GapAtLeast := fun _ _ => True }, ?_⟩
    intro h
    obtain ⟨_, hQ, _⟩ := h () trivial
    exact hQ

end ObrigacoesParametros

#print axioms ObrigacoesParametros.hodge_depende_do_modelo
#print axioms ObrigacoesParametros.bsd_depende_do_modelo
#print axioms ObrigacoesParametros.ym_depende_do_modelo
