import ATK.Oraculo.Folhas20261229
import ATK.ModelFidelity

/-!
# Auditoria de fidelidade do FINAL_ROOT real (30/12/2026)

Pergunta: alguma das 11 folhas, dos 14 campos de `Lacunas` ou dos 4 metadados de `SReal` admite
uma testemunha formal que não corresponde ao problema clássico?

Resposta, com contramodelos explícitos:

1. **Metadados livres.** Em `ATK.FinalRootSpec.SReal H Y c f pr e`, os quatro metadados
   (`complete`, `faithful`, `provenance`, `empiricalValidation`) são proposições arbitrárias, sem
   vínculo com `H`, `Y` ou com qualquer auditoria. Com `False` em qualquer um o FINAL_ROOT fica
   vazio, qualquer que seja a matemática (`metadado_falso_esvazia`); com `True` nos quatro eles
   deixam de restringir (`metadados_verdadeiros`).
2. **Modelos `H` e `Y` livres.** As folhas `hodgeB5`, `hodgeO5`, `ymB7`, `ymO8` são enunciados sobre
   o modelo recebido. `hodgeTudo`/`ymTudo` as tornam verdadeiras sem matemática; `hodgeNada`/`ymNada`
   as tornam falsas (`folhas_hodge_ym_nao_decididas`). Logo nenhuma das quatro é decidida pela
   especificação atual.
3. **Consequência.** Com os modelos triviais e os metadados `True`, o FINAL_ROOT real é exatamente
   as 7 folhas restantes (`final_root_trivial_iff`): 4 das 11 folhas e os 4 metadados se preenchem
   sem matemática, e o alvo "clássico" de Hodge e YM vale nesses modelos (`alvo_hodge_ym_trivial`).

Este arquivo não altera o FINAL_ROOT nem contagem alguma; só fixa as brechas como teoremas.
A correção está em `ATK.Oraculo.GateFidelidade20261230`.
-/

namespace ATK.Oraculo.Fidelidade

open ATK.Conditional.Hodge ATK.Conditional.YangMills ATK.FinalRootSpec

/-! ## 1. Metadados -/

/-- Um metadado `False` esvazia o FINAL_ROOT, qualquer que seja a matemática. -/
theorem metadado_falso_esvazia (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) (f pr e : Prop) :
    ¬ Nonempty (FINAL_ROOT (SReal H Y False f pr e)) := fun h =>
  ((final_root_real_nonempty_iff H Y False f pr e).mp h).1

/-- Com os quatro metadados `True`, eles não restringem nada: o FINAL_ROOT é exatamente `Lacunas`. -/
theorem metadados_verdadeiros (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) :
    Nonempty (FINAL_ROOT (SReal H Y True True True True)) ↔ ATK.ClosedMathReal.Lacunas H Y :=
  (final_root_real_nonempty_iff H Y True True True True).trans
    ⟨fun h => h.2.2.2.2, fun h => ⟨trivial, trivial, trivial, trivial, h⟩⟩

/-! ## 2. Contramodelos de Hodge -/

/-- Toda classe é de Hodge e algébrica (é o `trivialHodge` de `ATK.ModelFidelity`). -/
def hodgeTudo : HodgeModel.{0, 0} where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => True

/-- Toda classe é de Hodge e nenhuma é algébrica. -/
def hodgeNada : HodgeModel.{0, 0} where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => False

theorem b5_tudo : ATK.Termos.Hodge.ponteB5 hodgeTudo :=
  fun _ _ _ _ _ _ => True.intro

theorem o5_tudo : ATK.Termos.Hodge.produtorO5 hodgeTudo :=
  fun _ _ _ _ _ _ _ => True.intro

theorem nao_b5_nada : ¬ ATK.Termos.Hodge.ponteB5 hodgeNada := fun h =>
  h () True.intro 0 () (Or.inl (Nat.zero_le 1)) True.intro

theorem nao_o5_nada : ¬ ATK.Termos.Hodge.produtorO5 hodgeNada := fun h =>
  h () True.intro 2 () (Nat.le_refl 2) (show 2 + 2 ≤ 4 from Nat.le_refl 4) True.intro

/-! ## 3. Contramodelos de Yang–Mills -/

/-- Todo predicado verdadeiro (é o `trivialYM` de `ATK.ModelFidelity`). -/
def ymTudo : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ _ => True
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => True
  GapAtLeast := fun _ _ => True

/-- Axiomas OS satisfeitos, mas nenhuma teoria quântica, nenhum decaimento, nenhum gap. -/
def ymNada : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ _ => False
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => False
  GapAtLeast := fun _ _ => False

theorem b7_tudo : ATK.Termos.YM.ponteB7 ymTudo :=
  fun _ _ _ => ⟨True.intro, fun _ _ => True.intro⟩

theorem o8_tudo : ATK.Termos.YM.produtorO8 ymTudo :=
  fun _ _ => ⟨(), True.intro, 1, zero_lt_one, True.intro⟩

theorem nao_b7_nada : ¬ ATK.Termos.YM.ponteB7 ymNada := fun h =>
  (h () () True.intro).1

theorem nao_o8_nada : ¬ ATK.Termos.YM.produtorO8 ymNada := fun h => by
  obtain ⟨_, _, _, _, hc⟩ := h () True.intro
  exact hc

/-- **As quatro folhas de Hodge e YM não são decididas pela especificação**: cada uma é verdadeira
num modelo e falsa noutro. -/
theorem folhas_hodge_ym_nao_decididas :
    (ATK.Termos.Hodge.ponteB5 hodgeTudo ∧ ¬ ATK.Termos.Hodge.ponteB5 hodgeNada) ∧
    (ATK.Termos.Hodge.produtorO5 hodgeTudo ∧ ¬ ATK.Termos.Hodge.produtorO5 hodgeNada) ∧
    (ATK.Termos.YM.ponteB7 ymTudo ∧ ¬ ATK.Termos.YM.ponteB7 ymNada) ∧
    (ATK.Termos.YM.produtorO8 ymTudo ∧ ¬ ATK.Termos.YM.produtorO8 ymNada) :=
  ⟨⟨b5_tudo, nao_b5_nada⟩, ⟨o5_tudo, nao_o5_nada⟩, ⟨b7_tudo, nao_b7_nada⟩, ⟨o8_tudo, nao_o8_nada⟩⟩

/-- O alvo "clássico" de Hodge e YM em `alvo_classico_de_final_root` é relativo ao modelo:
nos modelos triviais ele vale sem matemática. -/
theorem alvo_hodge_ym_trivial : HodgeConjecture hodgeTudo ∧ ClayYM ymTudo :=
  ⟨fun _ _ _ _ _ => True.intro, fun _ _ => ⟨(), True.intro, 1, zero_lt_one, True.intro⟩⟩

/-- Os modelos triviais daqui coincidem com os de `ATK.ModelFidelity`. -/
theorem tudo_eq_trivial : hodgeTudo = ATK.ModelFidelity.trivialHodge ∧
    ymTudo = ATK.ModelFidelity.trivialYM :=
  ⟨rfl, rfl⟩

/-! ## 4. O FINAL_ROOT real nos modelos triviais -/

/-- **Brecha**: com `hodgeTudo`, `ymTudo` e os quatro metadados `True`, o FINAL_ROOT real é
exatamente as 7 folhas que não dependem de `H` e `Y`. Quatro folhas e quatro metadados se preenchem
sem matemática. -/
theorem final_root_trivial_iff :
    Nonempty (FINAL_ROOT (SReal hodgeTudo ymTudo True True True True)) ↔
      (ATK.Termos.RH.produtor ∧ ATK.Termos.Beal.produtor ∧
        ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS ∧
        ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ∧
        ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto ∧
        ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto ∧
        ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto) :=
  (ATK.Oraculo.final_root_iff_folhas hodgeTudo ymTudo True True True True).trans
    ⟨fun ⟨_, _, _, _, f⟩ => ⟨f.rh, f.beal, f.nsO3, f.pnp, f.bsdB6, f.bsdO6, f.bsdO7⟩,
     fun ⟨a, b, c, d, e, g, i⟩ =>
       ⟨trivial, trivial, trivial, trivial,
        ⟨a, b, c, d, e, g, i, b5_tudo, o5_tudo, b7_tudo, o8_tudo⟩⟩⟩

end ATK.Oraculo.Fidelidade

#print axioms ATK.Oraculo.Fidelidade.metadado_falso_esvazia
#print axioms ATK.Oraculo.Fidelidade.metadados_verdadeiros
#print axioms ATK.Oraculo.Fidelidade.folhas_hodge_ym_nao_decididas
#print axioms ATK.Oraculo.Fidelidade.alvo_hodge_ym_trivial
#print axioms ATK.Oraculo.Fidelidade.tudo_eq_trivial
#print axioms ATK.Oraculo.Fidelidade.final_root_trivial_iff
