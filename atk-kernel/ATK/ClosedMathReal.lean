import ATK.NSCriterio
import ATK.MordellWeilGeral
import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.Termos
import ATK.CookLevinNP
import ATK.BSDRefinada

/-!
# CLOSED_MATH = true sobre os enunciados reais — a forma condicional

`ATK.ClosedMath.SevenStatements M` fala de modelos `M`. Aqui o alvo usa os **enunciados reais**
que a Mathlib e as ligações já exprimem:

| problema | enunciado real | origem |
|---|---|---|
| RH | `RiemannHypothesis` | Mathlib |
| Beal | `∀ a b c x y z, … aˣ + bʸ = cᶻ → ∃ p primo, p ∣ a, b, c` | `ATK.Conditional.Beal` |
| NS | Clay (A): para `ν > 0` e `u₀ ∈ 𝓢(ℝ³, ℝ³)` com `div u₀ = 0`, existe solução suave global com energia limitada | `ATK.LigacaoNS` |
| P vs NP | `classeP ≠ classeNP` sobre `Turing.FinTM2` em tempo polinomial | `ATK.LigacaoPNP` |
| BSD | Clay (posto) **e** fórmula refinada, para toda curva elíptica sobre `ℚ`, com `WeierstrassCurve.LFunction` | `ATK.LigacaoBSD`, `ATK.BSDRefinada` |
| Hodge | **não exprimível na Mathlib** (falta a cohomologia de variedades projetivas e a classe de ciclo) | modelo `H` |
| YM | **não exprimível na Mathlib** (falta teoria de calibre quântica em `ℝ⁴`) | modelo `Y` |

`closedMath_real` prova o alvo a partir das **lacunas reais** (`Lacunas`): os produtores abertos e
as pontes publicadas que ainda não estão no kernel. A ponte de Cook–Levin (B4) e o critério de
Báez-Duarte (B1) já estão provados e **não** entram como hipótese.

O que o kernel mostra a seguir (`lacunas_*_iff`): para RH, Beal e P vs NP a lacuna é
**equivalente** ao enunciado real. Supor a lacuna é supor a conjectura.

Não existe teorema `closed_math_real : EnunciadosReais` sem hipóteses. O portão
`ATK/ClosedMathGate.lean` continua ausente e **CLOSED_MATH continua false**.
-/

open scoped ENNReal

namespace ATK.ClosedMathReal

open ATK.Termos

/-- Navier–Stokes, enunciado (A) do Clay, sobre os objetos da Mathlib. -/
def NSReal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : SchwartzMap ATK.LigacaoNS.E3 ATK.LigacaoNS.E3,
    (∀ x, ATK.LigacaoNS.div u₀ x = 0) → ∃ U P, ATK.LigacaoNS.SolucaoGlobal ν u₀ U P

/-- Os enunciados reais exprimíveis hoje: RH, Beal, NS (A), P ≠ NP e BSD completo. -/
def EnunciadosReais : Prop :=
  RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjecture ∧ NSReal ∧ ATK.LigacaoPNP.PneNP ∧
    ATK.BSDRefinada.ClayBSDCompleto

/-- O alvo completo: os cinco reais, mais Hodge e YM sobre modelos (ainda sem enunciado real). -/
def ClosedMathRealAlvo (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  EnunciadosReais ∧ ATK.Conditional.Hodge.HodgeConjecture H ∧ ATK.Conditional.YangMills.ClayYM Y

/-- As lacunas reais: produtores abertos (`OPEN_MATH`) e pontes publicadas não formalizadas. -/
structure Lacunas (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  /-- O1: não há zero não trivial de ζ fora da reta crítica. -/
  rh : RH.produtor
  /-- O2: exclusão do resíduo de descida de Beal. -/
  beal : Beal.produtor
  /-- B3: critério de explosão de Leray (publicado). -/
  nsB3 : NS.ponteB3 ATK.LigacaoNS.modeloNS
  /-- O3: cota a priori de enstrofia. -/
  nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS
  /-- O4: SAT ∉ P sobre as máquinas da Mathlib. -/
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  /-- Modularidade das curvas elípticas sobre ℚ (Wiles, Taylor–Wiles, BCDT; publicado). -/
  modularidade : ATK.LigacaoBSD.Modularidade
  /-- Teorema de Mordell–Weil (publicado). -/
  mordellWeil : ATK.LigacaoBSD.MordellWeil
  /-- B6: Gross–Zagier–Kolyvagin (publicado). -/
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  /-- O6: BSD para posto ≥ 2. -/
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  /-- O7: fórmula refinada. -/
  bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  /-- B5 e O5 de Hodge, sobre o modelo `H`. -/
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  /-- B7 e O8 de Yang–Mills, sobre o modelo `Y`. -/
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- As lacunas reais: produtores abertos (`OPEN_MATH`) e pontes publicadas não formalizadas. -/
structure LacunasQ (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  /-- O1: não há zero não trivial de ζ fora da reta crítica. -/
  rh : RH.produtorQ
  /-- O2: exclusão do resíduo de descida de Beal. -/
  beal : Beal.produtor
  /-- O3: cota a priori de enstrofia. -/
  nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS
  /-- O4: SAT ∉ P sobre as máquinas da Mathlib. -/
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  /-- Modularidade das curvas elípticas sobre ℚ (Wiles, Taylor–Wiles, BCDT; publicado). -/
  modularidade : ATK.LigacaoBSD.Modularidade
  /-- B6: Gross–Zagier–Kolyvagin (publicado). -/
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  /-- O6: BSD para posto ≥ 2. -/
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  /-- O7: fórmula refinada. -/
  bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  /-- B5 e O5 de Hodge, sobre o modelo `H`. -/
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  /-- B7 e O8 de Yang–Mills, sobre o modelo `Y`. -/
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- These are filled fields, no longer assumptions of the original structure. -/
theorem LacunasQ.nsB3 {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (_L : LacunasQ H Y) :
    NS.ponteB3 ATK.LigacaoNS.modeloNS := ATK.NSCriterio.criterio

theorem LacunasQ.mordellWeil {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (_L : LacunasQ H Y) :
    ATK.LigacaoBSD.MordellWeil := ATK.MordellWeilGeral.mordellWeil

/-- As 12 posições abertas de `LacunasQ` preenchem as 14 de `Lacunas`: o produtor de RH
    qualificado (`QualifiedZero .cardinal`) é o vazio de zeros fora da reta, e as duas
    posições restantes (B3 de NS, Mordell–Weil) já estão provadas. -/
theorem LacunasQ.toLacunas {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} (L : LacunasQ H Y) : Lacunas H Y :=
  ⟨RH.produtor_iff_empty.mp L.rh, L.beal, ATK.NSCriterio.criterio, L.nsO3, L.pnp, L.modularidade,
   ATK.MordellWeilGeral.mordellWeil, L.bsdB6, L.bsdO6, L.bsdO7, L.hodgeB5, L.hodgeO5, L.ymB7, L.ymO8⟩

theorem lacunasQ_iff {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} : LacunasQ H Y ↔ Lacunas H Y :=
  ⟨LacunasQ.toLacunas, fun L => ⟨RH.produtor_iff_empty.mpr L.rh, L.beal, L.nsO3, L.pnp,
    L.modularidade, L.bsdB6, L.bsdO6, L.bsdO7, L.hodgeB5, L.hodgeO5, L.ymB7, L.ymO8⟩⟩

/-- **CLOSED_MATH sobre os enunciados reais, na forma condicional**: as lacunas dão o alvo. -/
theorem closedMath_real {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (L : Lacunas H Y) :
    ClosedMathRealAlvo H Y :=
  ⟨⟨RH.fecha L.rh,
    Beal.fecha L.beal,
    ATK.LigacaoNS.clayA_iff.mp (NS.fecha L.nsB3 L.nsO3),
    ATK.ModeloPNP.fiel.mp (PNP.fecha ATK.CookLevinNP.cookLevin L.pnp),
    (ATK.BSDRefinada.bsdFull_iff L.modularidade L.mordellWeil).mp
      (BSD.fecha L.bsdB6 L.bsdO6 L.bsdO7)⟩,
   Hodge.fecha L.hodgeB5 L.hodgeO5,
   YM.fecha L.ymB7 L.ymO8⟩

/-- Só os cinco enunciados reais. -/
theorem enunciadosReais_de_lacunas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (L : Lacunas H Y) : EnunciadosReais :=
  (closedMath_real L).1

/-! ## O que o kernel mostra: as lacunas são as conjecturas -/

/-- RH: a lacuna é **equivalente** ao enunciado real. -/
theorem lacuna_rh_iff : RH.produtor ↔ RiemannHypothesis := RH.exato

/-- Beal: a lacuna é **equivalente** ao enunciado real. -/
theorem lacuna_beal_iff : Beal.produtor ↔ ATK.Conditional.Beal.BealConjecture := Beal.exato

/-- P vs NP: com Cook–Levin provado no kernel, a lacuna é **equivalente** a `P ≠ NP` real. -/
theorem lacuna_pnp_iff :
    PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ↔ ATK.LigacaoPNP.PneNP :=
  (PNP.exato ATK.CookLevinNP.cookLevin).trans ATK.ModeloPNP.fiel

/-- Para RH, Beal e P vs NP, supor as lacunas é exatamente supor os enunciados reais. -/
theorem tres_lacunas_iff :
    (RH.produtor ∧ Beal.produtor ∧ PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) ↔
      (RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjecture ∧ ATK.LigacaoPNP.PneNP) :=
  and_congr lacuna_rh_iff (and_congr lacuna_beal_iff lacuna_pnp_iff)

/-- Cada lacuna é necessária: refutar um enunciado real derruba toda estrutura de lacunas. -/
theorem sem_lacunas_se_refutado {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (h : ¬ EnunciadosReais) :
    IsEmpty (Lacunas H Y) :=
  ⟨fun L => h (enunciadosReais_de_lacunas L)⟩

end ATK.ClosedMathReal

#print axioms ATK.ClosedMathReal.closedMath_real
#print axioms ATK.ClosedMathReal.enunciadosReais_de_lacunas
#print axioms ATK.ClosedMathReal.lacuna_rh_iff
#print axioms ATK.ClosedMathReal.lacuna_beal_iff
#print axioms ATK.ClosedMathReal.lacuna_pnp_iff
#print axioms ATK.ClosedMathReal.tres_lacunas_iff
#print axioms ATK.ClosedMathReal.sem_lacunas_se_refutado

namespace ATK.ClosedMathReal

/-- The migrated actual target entails exactly the previous classical
    formulation. This theorem compares original propositions, not status codes. -/
theorem alvo_iff_formulacoes_classicas
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    ClosedMathRealAlvo H Y ↔
      (RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjecture ∧ NSReal ∧
        ATK.LigacaoPNP.PneNPClassical ∧ ATK.BSDRefinada.ClayBSDCompleto) ∧
      ATK.Conditional.Hodge.HodgeConjecture H ∧
      ATK.Conditional.YangMills.ClayYM Y := by
  unfold ClosedMathRealAlvo EnunciadosReais
  rw [← ATK.LigacaoPNP.pneNPClassical_iff]

end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.alvo_iff_formulacoes_classicas

namespace ATK.ClosedMathReal
open ATK.Termos

inductive ExactObligation where
  | rh
  | beal
  | nsB3
  | nsO3
  | pnp
  | modularidade
  | mordellWeil
  | bsdB6
  | bsdO6
  | bsdO7
  | hodgeB5
  | hodgeO5
  | ymB7
  | ymO8
  deriving DecidableEq

def exactStatement (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : ExactObligation → Prop
  | .rh => RH.produtorQ
  | .beal => Beal.produtor
  | .nsB3 => NS.ponteB3 ATK.LigacaoNS.modeloNS
  | .nsO3 => NS.produtorO3 ATK.LigacaoNS.modeloNS
  | .pnp => PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  | .modularidade => ATK.LigacaoBSD.Modularidade
  | .mordellWeil => ATK.LigacaoBSD.MordellWeil
  | .bsdB6 => BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  | .bsdO6 => BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  | .bsdO7 => BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  | .hodgeB5 => Hodge.ponteB5 H
  | .hodgeO5 => Hodge.produtorO5 H
  | .ymB7 => YM.ponteB7 Y
  | .ymO8 => YM.produtorO8 Y

noncomputable def exactGap (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (i : ExactObligation) : ℝ≥0∞ := by
  classical
  exact if exactStatement H Y i then 0 else ⊤

theorem exactGap_bounds (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (i : ExactObligation) :
    0 ≤ exactGap H Y i ∧ exactGap H Y i ≤ ⊤ :=
  ⟨bot_le, le_top⟩

theorem exactGap_zero (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (i : ExactObligation) :
    exactGap H Y i = 0 ↔ exactStatement H Y i := by
  classical
  by_cases h : exactStatement H Y i <;> simp [exactGap, h]

theorem exactGap_top (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (i : ExactObligation) :
    exactGap H Y i = ⊤ ↔ ¬ exactStatement H Y i := by
  classical
  by_cases h : exactStatement H Y i <;> simp [exactGap, h]

theorem lacunas_iff_exact_zero (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) :
    LacunasQ H Y ↔ ∀ i, exactGap H Y i = 0 := by
  constructor
  · intro L i
    apply (exactGap_zero H Y i).mpr
    cases i
    · exact L.rh
    · exact L.beal
    · exact L.nsB3
    · exact L.nsO3
    · exact L.pnp
    · exact L.modularidade
    · exact L.mordellWeil
    · exact L.bsdB6
    · exact L.bsdO6
    · exact L.bsdO7
    · exact L.hodgeB5
    · exact L.hodgeO5
    · exact L.ymB7
    · exact L.ymO8
  · intro h
    exact {
      rh := (exactGap_zero H Y .rh).mp (h .rh)
      beal := (exactGap_zero H Y .beal).mp (h .beal)
      nsO3 := (exactGap_zero H Y .nsO3).mp (h .nsO3)
      pnp := (exactGap_zero H Y .pnp).mp (h .pnp)
      modularidade := (exactGap_zero H Y .modularidade).mp (h .modularidade)
      bsdB6 := (exactGap_zero H Y .bsdB6).mp (h .bsdB6)
      bsdO6 := (exactGap_zero H Y .bsdO6).mp (h .bsdO6)
      bsdO7 := (exactGap_zero H Y .bsdO7).mp (h .bsdO7)
      hodgeB5 := (exactGap_zero H Y .hodgeB5).mp (h .hodgeB5)
      hodgeO5 := (exactGap_zero H Y .hodgeO5).mp (h .hodgeO5)
      ymB7 := (exactGap_zero H Y .ymB7).mp (h .ymB7)
      ymO8 := (exactGap_zero H Y .ymO8).mp (h .ymO8)
    }

theorem closedMath_exact (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0})
    (h : ∀ i, exactGap H Y i = 0) : ClosedMathRealAlvo H Y :=
  closedMath_real ((lacunas_iff_exact_zero H Y).mpr h).toLacunas

end ATK.ClosedMathReal

#print axioms ATK.ClosedMathReal.lacunas_iff_exact_zero
#print axioms ATK.ClosedMathReal.closedMath_exact

namespace ATK.ClosedMathReal

/-- Evidence is dependent on the actual proposition. Pending is not an
    inhabitant, not a false claim and not a null numerical coordinate. -/
inductive FieldEvidence (P : Prop) where
  | proved : P → FieldEvidence P
  | refuted : (¬ P) → FieldEvidence P
  | pending : FieldEvidence P

def FieldEvidence.ready {P : Prop} : FieldEvidence P → Prop
  | .proved _ => True
  | .refuted _ => False
  | .pending => False

theorem FieldEvidence.sound {P : Prop} (v : FieldEvidence P) (h : v.ready) : P := by
  cases v with
  | proved hp => exact hp
  | refuted _ => exact False.elim h
  | pending => exact False.elim h

def EvidenceVector (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :=
  (i : ExactObligation) → FieldEvidence (exactStatement H Y i)

/-- These two original proofs are already supplied; all other positions
    remain explicitly pending here, not asserted false. -/
def knownEvidence (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) : EvidenceVector H Y
  | .nsB3 => .proved ATK.NSCriterio.criterio
  | .mordellWeil => .proved ATK.MordellWeilGeral.mordellWeil
  | _ => .pending

theorem knownEvidence_ready_iff (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (i : ExactObligation) :
    (knownEvidence H Y i).ready ↔ i = .nsB3 ∨ i = .mordellWeil := by
  cases i <;> simp [knownEvidence,FieldEvidence.ready]

/-- Only proof-carrying coordinates, not metadata or pending states, feed
    all fourteen original fields directly. -/
theorem lacunas_from_evidence {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (v : EvidenceVector H Y) (h : ∀ i, i ≠ .nsB3 → i ≠ .mordellWeil → (v i).ready) : LacunasQ H Y :=
  ⟨(v .rh).sound (h .rh (by decide) (by decide)), (v .beal).sound (h .beal (by decide) (by decide)),
   (v .nsO3).sound (h .nsO3 (by decide) (by decide)),
   (v .pnp).sound (h .pnp (by decide) (by decide)), (v .modularidade).sound (h .modularidade (by decide) (by decide)),
   (v .bsdB6).sound (h .bsdB6 (by decide) (by decide)),
   (v .bsdO6).sound (h .bsdO6 (by decide) (by decide)), (v .bsdO7).sound (h .bsdO7 (by decide) (by decide)),
   (v .hodgeB5).sound (h .hodgeB5 (by decide) (by decide)), (v .hodgeO5).sound (h .hodgeO5 (by decide) (by decide)),
   (v .ymB7).sound (h .ymB7 (by decide) (by decide)), (v .ymO8).sound (h .ymO8 (by decide) (by decide))⟩

theorem closedMath_from_evidence {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (v : EvidenceVector H Y) (h : ∀ i, i ≠ .nsB3 → i ≠ .mordellWeil → (v i).ready) : ClosedMathRealAlvo H Y :=
  closedMath_real (lacunas_from_evidence v h).toLacunas

end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.FieldEvidence.sound
#print axioms ATK.ClosedMathReal.knownEvidence
#print axioms ATK.ClosedMathReal.knownEvidence_ready_iff
#print axioms ATK.ClosedMathReal.lacunas_from_evidence
#print axioms ATK.ClosedMathReal.closedMath_from_evidence

#print axioms ATK.ClosedMathReal.LacunasQ.nsB3
#print axioms ATK.ClosedMathReal.LacunasQ.mordellWeil

namespace ATK.ClosedMathReal
/-- DC-014: composição direta, sem obrigatoriedade da estrutura LacunasQ.
    Cada argumento é uma prova do enunciado correspondente. -/
theorem closedMath_direct {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (rh : RiemannHypothesis)
    (beal : ATK.Conditional.Beal.BealConjectureQ)
    (ns : NSReal)
    (pnp : ATK.LigacaoPNP.PneNP)
    (bsd : ATK.BSDRefinada.ClayBSDCompleto)
    (hodge : ATK.Conditional.Hodge.HodgeConjectureQ H)
    (ym : ATK.Conditional.YangMills.ClayYMQ Y) :
    ClosedMathRealAlvo H Y :=
  ⟨⟨rh, beal, ns, pnp, bsd⟩, hodge, ym⟩

end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.closedMath_direct
