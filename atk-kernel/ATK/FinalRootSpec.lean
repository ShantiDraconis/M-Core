import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.FinalRoot
import ATK.ClosedMathReal

/-!
# ATK — `FINAL_ROOT` com especificação fixa: o que um testemunho `⟨I, v⟩` exige

`MCore.GlobalVerification.V2` (biblioteca `lean/MCore`) define `FINAL_ROOT S` para uma especificação
`S` arbitrária. Enquanto `S` não for fixa, o tipo é habitado por qualquer especificação com
`statement := fun _ => True`, e `some ⟨I, v⟩` não certifica nada.

Este arquivo fixa `S` com os enunciados de `ATK.FinalRoot.Produtores M` e prova:

* `produtores_iff`: os oito enunciados da especificação ⟺ `Produtores M`;
* `produtores_de_final_root`: todo testemunho `⟨I, v⟩` entrega `Produtores M`;
* `fieis_de_final_root`: entrega RH (`IsEmpty ZeroFora`) e o residual de Beal sem nenhuma ponte;
* `raiz_de_final_root`: com as pontes restantes, entrega os sete enunciados (`Raiz M`);
* `final_root_nonempty_iff`: o tipo é habitado **exatamente** quando os metadados valem e os oito
  produtores valem.

**Verificação semântica.** `SClay M` vale para qualquer `M`, e o kernel já certificou que nos modelos
de brinquedo os enunciados paramétricos de NS e P vs NP ficam triviais (`ns_depende_do_modelo`,
`pnp_depende_do_modelo`). Por isso a especificação fiel é `SReal H Y`: uma obrigação, as lacunas reais
`ATK.ClosedMathReal.Lacunas H Y` (NS em `modeloNS`, P vs NP em `modeloPNP` com SAT, BSD em
`modeloCompleto`; Hodge e YM sobre os modelos `H`, `Y`). Provas:

* `lacunas_de_final_root_real`, `alvo_de_final_root_real`: todo testemunho dá as lacunas reais e,
  por `closedMath_real`, o alvo real;
* `final_root_real_nonempty_iff`: habitado exatamente quando os metadados e `Lacunas H Y` valem.

`VerificationSpec`, `UniversalIndex`, `VERIFIED_INDEX` e `FINAL_ROOT` repetem os campos da V2,
porque o `atk-kernel` não importa `lean/MCore`. Nada aqui prova um produtor: o arquivo diz que
escrever `FINAL_ROOT = some ⟨I, v⟩` é o mesmo que provar os produtores.
-/

open scoped ENNReal

namespace ATK.FinalRootSpec

open ATK.ClosedMath ATK.FinalRoot

/-- Espelho de `MCore.GlobalVerification.VerificationSpec` (sem `required`: aqui as obrigações
são exatamente os pontos produtores). -/
structure VerificationSpec where
  Obligation : Type
  statement : Obligation → Prop
  complete : Prop
  faithful : Prop
  provenance : Prop
  empiricalValidation : Prop

/-- Espelho de `MCore.GlobalVerification.UniversalIndex`. -/
structure UniversalIndex (S : VerificationSpec) where
  covered : S.Obligation → Prop
  dependency : S.Obligation → S.Obligation → Prop

/-- Espelho de `MCore.GlobalVerification.VERIFIED_INDEX`. -/
abbrev VERIFIED_INDEX {S : VerificationSpec} (I : UniversalIndex S) : Prop :=
  S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧
  (∀ p, I.covered p) ∧ WellFounded I.dependency ∧
  (∀ p, S.statement p)

/-- Espelho de `MCore.GlobalVerification.V2.FINAL_ROOT`. -/
abbrev FINAL_ROOT (S : VerificationSpec) : Type :=
  { I : UniversalIndex S // VERIFIED_INDEX I }

/-- Os oito pontos produtores: os campos de `Produtores M`. -/
inductive Ponto where
  | rh | beal | ns | pnp | hodge | bsdRank | bsdRefined | ym

/-- O enunciado de cada ponto é exatamente o tipo do campo correspondente de `Produtores M`. -/
def enunciado (M : Models) : Ponto → Prop
  | .rh => IsEmpty ATK.ForaDaLinha.ZeroFora
  | .beal => ATK.BealCompleto.ExclusaoResidualFinal
  | .ns => ATK.Conditional.NavierStokes.EnstrophyAPrioriBound M.ns
  | .pnp => ATK.Conditional.PvsNP.SATNotInP M.cx M.sat
  | .hodge => ATK.Conditional.Hodge.MiddleCodimension M.hodge
  | .bsdRank => ATK.Conditional.BSD.RankOpen M.bsd
  | .bsdRefined => ATK.Conditional.BSD.RefinedOpen M.bsd
  | .ym => ATK.Conditional.YangMills.ConstructiveYM4D M.ym

/-- A especificação Clay: obrigações = os oito pontos, enunciados = `enunciado M`; os quatro
metadados da V2 ficam como parâmetros explícitos. -/
abbrev SClay (M : Models) (complete faithful provenance empirical : Prop) : VerificationSpec where
  Obligation := Ponto
  statement := enunciado M
  complete := complete
  faithful := faithful
  provenance := provenance
  empiricalValidation := empirical

/-- Os oito enunciados da especificação são exatamente `Produtores M`. -/
theorem produtores_iff (M : Models) : (∀ p, enunciado M p) ↔ Produtores M := by
  constructor
  · intro h
    exact ⟨h .rh, h .beal, h .ns, h .pnp, h .hodge, h .bsdRank, h .bsdRefined, h .ym⟩
  · intro h p
    cases p
    · exact h.rh
    · exact h.beal
    · exact h.ns
    · exact h.pnp
    · exact h.hodge
    · exact h.bsdRank
    · exact h.bsdRefined
    · exact h.ym

/-- **Todo testemunho `⟨I, v⟩` do `FINAL_ROOT` Clay entrega os produtores.** -/
theorem produtores_de_final_root {M : Models} {c f pr e : Prop}
    (r : FINAL_ROOT (SClay M c f pr e)) : Produtores M :=
  (produtores_iff M).mp r.2.2.2.2.2.2.2

/-- Os dois produtores com enunciado oficial saem do testemunho sem nenhuma ponte. -/
theorem fieis_de_final_root {M : Models} {c f pr e : Prop}
    (r : FINAL_ROOT (SClay M c f pr e)) :
    IsEmpty ATK.ForaDaLinha.ZeroFora ∧ ATK.BealCompleto.ExclusaoResidualFinal :=
  ⟨(produtores_de_final_root r).rh, (produtores_de_final_root r).beal⟩

/-- Com as pontes restantes, o testemunho entrega os sete enunciados. -/
theorem raiz_de_final_root {M : Models} {c f pr e : Prop} (hP : PontesRestantes M)
    (r : FINAL_ROOT (SClay M c f pr e)) : Raiz M :=
  raiz_de_produtores hP (produtores_de_final_root r)

/-- **Exatidão**: o `FINAL_ROOT` Clay é habitado exatamente quando os metadados valem e os oito
produtores valem. -/
theorem final_root_nonempty_iff (M : Models) (c f pr e : Prop) :
    Nonempty (FINAL_ROOT (SClay M c f pr e)) ↔ c ∧ f ∧ pr ∧ e ∧ Produtores M := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, (produtores_iff M).mp r.2.2.2.2.2.2.2⟩
  · rintro ⟨hc, hf, hpr, he, hO⟩
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, hc, hf, hpr, he, fun _ => trivial, ?_,
      (produtores_iff M).mpr hO⟩⟩
    exact WellFounded.intro fun a => Acc.intro a fun _ h => False.elim h

/-! ## Especificação fiel: as lacunas reais -/

/-- **Especificação real**: uma obrigação, `ATK.ClosedMathReal.Lacunas H Y` (oito produtores e seis
pontes publicadas sobre os modelos genuínos de NS, P vs NP e BSD; Hodge e YM sobre `H`, `Y`). -/
abbrev SReal (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0})
    (complete faithful provenance empirical : Prop) : VerificationSpec where
  Obligation := Unit
  statement := fun _ => ATK.ClosedMathReal.Lacunas H Y
  complete := complete
  faithful := faithful
  provenance := provenance
  empiricalValidation := empirical

/-- Todo testemunho do `FINAL_ROOT` real entrega as lacunas reais. -/
theorem lacunas_de_final_root_real {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} {c f pr e : Prop}
    (r : FINAL_ROOT (SReal H Y c f pr e)) : ATK.ClosedMathReal.Lacunas H Y :=
  r.2.2.2.2.2.2.2 ()

/-- ... e, por `closedMath_real`, o alvo sobre os enunciados reais. -/
theorem alvo_de_final_root_real {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} {c f pr e : Prop}
    (r : FINAL_ROOT (SReal H Y c f pr e)) : ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real (lacunas_de_final_root_real r)

/-- **Exatidão, versão fiel**: o `FINAL_ROOT` real é habitado exatamente quando os metadados valem
e as lacunas reais valem. -/
theorem final_root_real_nonempty_iff (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop) :
    Nonempty (FINAL_ROOT (SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ ATK.ClosedMathReal.Lacunas H Y := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2 ()⟩
  · rintro ⟨hc, hf, hpr, he, hL⟩
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, hc, hf, hpr, he, fun _ => trivial, ?_,
      fun _ => hL⟩⟩
    exact WellFounded.intro fun a => Acc.intro a fun _ h => False.elim h

end ATK.FinalRootSpec

#print axioms ATK.FinalRootSpec.produtores_iff
#print axioms ATK.FinalRootSpec.produtores_de_final_root
#print axioms ATK.FinalRootSpec.fieis_de_final_root
#print axioms ATK.FinalRootSpec.raiz_de_final_root
#print axioms ATK.FinalRootSpec.final_root_nonempty_iff
#print axioms ATK.FinalRootSpec.lacunas_de_final_root_real
#print axioms ATK.FinalRootSpec.alvo_de_final_root_real
#print axioms ATK.FinalRootSpec.final_root_real_nonempty_iff

namespace ATK.FinalRootSpec

/-- Exact residual of a specification obligation; not a decision procedure. -/
noncomputable def obligationResidual (S : VerificationSpec) (p : S.Obligation) : ℝ≥0∞ := by
  classical
  exact if S.statement p then 0 else ⊤

theorem obligationResidual_zero (S : VerificationSpec) (p : S.Obligation) :
    obligationResidual S p = 0 ↔ S.statement p := by
  classical
  by_cases h : S.statement p <;> simp [obligationResidual, h]

theorem obligationResidual_top (S : VerificationSpec) (p : S.Obligation) :
    obligationResidual S p = ⊤ ↔ ¬ S.statement p := by
  classical
  by_cases h : S.statement p <;> simp [obligationResidual, h]

theorem obligationResidual_bounds (S : VerificationSpec) (p : S.Obligation) :
    0 ≤ obligationResidual S p ∧ obligationResidual S p ≤ ⊤ :=
  ⟨bot_le, le_top⟩

theorem verified_index_exact_iff {S : VerificationSpec} (I : UniversalIndex S) :
    VERIFIED_INDEX I ↔
      S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧
      (∀ p, I.covered p) ∧ WellFounded I.dependency ∧
      (∀ p, obligationResidual S p = 0) := by
  simp only [VERIFIED_INDEX, obligationResidual_zero]

theorem final_root_exact_zero {S : VerificationSpec} (r : FINAL_ROOT S)
    (p : S.Obligation) : obligationResidual S p = 0 :=
  (obligationResidual_zero S p).mpr (r.2.2.2.2.2.2.2 p)

theorem final_root_exact_top_empty {S : VerificationSpec} (p : S.Obligation)
    (h : obligationResidual S p = ⊤) : IsEmpty (FINAL_ROOT S) :=
  ⟨fun r => (obligationResidual_top S p).mp h
    ((obligationResidual_zero S p).mp (final_root_exact_zero r p))⟩

end ATK.FinalRootSpec

#print axioms ATK.FinalRootSpec.verified_index_exact_iff
#print axioms ATK.FinalRootSpec.final_root_exact_zero
#print axioms ATK.FinalRootSpec.final_root_exact_top_empty

namespace ATK.FinalRootSpec

/-- Same original FINAL_ROOT, with the pre-migration classical target recovered
    from its actual inhabitant. No other FINAL_ROOT is defined. -/
theorem alvo_classico_de_final_root
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} {c f pr e : Prop}
    (r : FINAL_ROOT (SReal H Y c f pr e)) :
      (RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjectureClassical ∧ ATK.ClosedMathReal.NSReal ∧
        ATK.LigacaoPNP.PneNPClassical ∧ ATK.BSDRefinada.ClayBSDCompleto) ∧
      ATK.Conditional.Hodge.HodgeConjectureClassical H ∧
      ATK.Conditional.YangMills.ClayYMClassical Y :=
  (ATK.ClosedMathReal.alvo_iff_formulacoes_classicas H Y).mp (alvo_de_final_root_real r)

end ATK.FinalRootSpec
#print axioms ATK.FinalRootSpec.alvo_classico_de_final_root

namespace ATK.FinalRootSpec

/-- Direct original consumer of a proof-carrying vector: pending/refuted fields
    cannot be passed as evidence of the original proposition. -/
theorem final_root_from_evidence
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (v : ATK.ClosedMathReal.EvidenceVector H Y)
    (h : ∀ i, i ≠ .nsB3 → i ≠ .mordellWeil → (v i).ready) :
    Nonempty (FINAL_ROOT (SReal H Y c f pr e)) :=
  (final_root_real_nonempty_iff H Y c f pr e).mpr
    ⟨hc,hf,hp,he,ATK.ClosedMathReal.lacunas_from_evidence v h⟩

end ATK.FinalRootSpec
#print axioms ATK.FinalRootSpec.final_root_from_evidence
