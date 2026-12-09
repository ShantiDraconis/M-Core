import Mathlib

/-!
# MCNF.ProvadoClasse — `Proved` como classe com vetor de exigências

Sem `sorry`, sem `axiom`. NÃO compilado (sem toolchain na sessão que o gerou):
rode `lake env lean mcnf/ProvadoClasse.lean`.

Cada exigência vale `nao` (0), `desconhecido` (1) ou `sim` (2) — a evidência é trivalente, não
booleana. O vetor `Req → Fin 3` tem ordem ponto a ponto e meet (composição de dependências).
Duas camadas:
* matemática (o que a prova precisa ser): enunciado fixado, sem hipóteses, quantificadores e
  domínio explícitos, dependências provadas, sem circularidade, teorema declarado;
* kernel (o que o auditor confere): compila, axiomas padrão, sem sorry/admit/axiom, tipo igual
  ao enunciado oficial, ligação fechada, fidelidade semântica, auditor recalculou.
`ProvadoMat` = camada matemática toda `sim`. `Certificado` = todas as exigências `sim`.
-/

namespace MCNF.ProvadoClasse

inductive Req where
  -- camada matemática
  | enunciadoFixado | semHipoteses | quantificadores | dominio
  | dependenciasProvadas | semCircularidade | teoremaDeclarado
  -- camada kernel
  | compila | axiomasPadrao | semSorryAxiom | tipoOficial
  | ligacaoFechada | fidelidadeSemantica | auditorRecalculou
  deriving DecidableEq, Repr

instance : Fintype Req where
  elems := {Req.enunciadoFixado, Req.semHipoteses, Req.quantificadores, Req.dominio, Req.dependenciasProvadas, Req.semCircularidade, Req.teoremaDeclarado, Req.compila, Req.axiomasPadrao, Req.semSorryAxiom, Req.tipoOficial, Req.ligacaoFechada, Req.fidelidadeSemantica, Req.auditorRecalculou}
  complete := by
    intro r
    cases r <;> simp

inductive Camada where | matematica | kernel
  deriving DecidableEq, Repr

def Req.camada : Req → Camada
  | .enunciadoFixado | .semHipoteses | .quantificadores | .dominio
  | .dependenciasProvadas | .semCircularidade | .teoremaDeclarado => .matematica
  | .compila | .axiomasPadrao | .semSorryAxiom | .tipoOficial
  | .ligacaoFechada | .fidelidadeSemantica | .auditorRecalculou => .kernel

/-- `0 = nao`, `1 = desconhecido`, `2 = sim`. -/
abbrev Vec := Req → Fin 3

def topo : Fin 3 := Fin.last 2

/-- Todas as exigências da camada matemática cumpridas. -/
def ProvadoMat (v : Vec) : Prop := ∀ r, r.camada = Camada.matematica → v r = topo

/-- Todas as exigências cumpridas (as duas camadas). -/
def Certificado (v : Vec) : Prop := ∀ r, v r = topo

theorem certificado_implica_prov {v : Vec} (h : Certificado v) : ProvadoMat v :=
  fun r _ => h r

/-- Composição de dependências: mínimo ponto a ponto. -/
def meet (a b : Vec) : Vec := fun r => min (a r) (b r)

private lemma min_eq_topo (x y : Fin 3) : min x y = topo ↔ x = topo ∧ y = topo := by
  constructor
  · intro h
    exact ⟨le_antisymm (Fin.le_last _) (h ▸ min_le_left x y),
           le_antisymm (Fin.le_last _) (h ▸ min_le_right x y)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Uma composição só é certificada se as duas partes são. -/
theorem meet_certificado (a b : Vec) :
    Certificado (meet a b) ↔ Certificado a ∧ Certificado b := by
  unfold Certificado meet
  constructor
  · intro h
    exact ⟨fun r => ((min_eq_topo _ _).1 (h r)).1, fun r => ((min_eq_topo _ _).1 (h r)).2⟩
  · rintro ⟨ha, hb⟩ r
    exact (min_eq_topo _ _).2 ⟨ha r, hb r⟩

/-- Quanto falta: soma de `2 − valor`. -/
def distancia (v : Vec) : ℕ := ∑ r, (2 - (v r).val)

theorem distancia_zero_iff (v : Vec) : distancia v = 0 ↔ Certificado v := by
  unfold distancia Certificado
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h r
    have h1 := h r (Finset.mem_univ r)
    have h2 := (v r).isLt
    exact Fin.ext (by rw [show topo = Fin.last 2 from rfl, Fin.val_last]; omega)
  · intro h r _
    rw [h r]
    simp [topo]

/-- Um vetor com uma exigência `nao` nunca é certificado. -/
theorem nao_bloqueia {v : Vec} {r : Req} (h : v r = 0) : ¬ Certificado v := by
  intro hc
  have := hc r
  rw [h] at this
  exact absurd this (by decide)

/-- Uma exigência só `desconhecido` também não certifica: falta revisão. -/
theorem desconhecido_bloqueia {v : Vec} {r : Req} (h : v r = 1) : ¬ Certificado v := by
  intro hc
  have := hc r
  rw [h] at this
  exact absurd this (by decide)

end MCNF.ProvadoClasse

#print axioms MCNF.ProvadoClasse.meet_certificado
#print axioms MCNF.ProvadoClasse.distancia_zero_iff


/-! Extended proof families. A vector is an audit claim, never a term of P.
NotProved is relative to a record; it is not the proposition ¬P.
The 0/1/2 order measures satisfaction, not probability or truth.
-/
namespace MCNF.ProvadoClasse

inductive Cause where
  | missingProof | unknownEvidence | missingBridge | missingModel
  | conditionalPremise | rejectedRoute | failedAudit | staleAudit
  | incompleteDependencies | semanticReview | archivedRoute
  deriving DecidableEq, Repr

inductive ProofRecord (P : Prop) where
  | notProved (cause : Cause)
  | conditional (Q : Prop) (bridge : Q → P)
  | proved (proof : P)
  | refuted (proof : ¬ P)

def extractPositive (P : Prop) (s : ProofRecord P) : Option (PLift P) :=
  match s with
  | .notProved c => none
  | .conditional Q h => none
  | .proved h => some ⟨h⟩
  | .refuted h => none

def extractNegative (P : Prop) (s : ProofRecord P) : Option (PLift (¬ P)) :=
  match s with
  | .notProved c => none
  | .conditional Q h => none
  | .proved h => none
  | .refuted h => some ⟨h⟩

structure PositiveCertificate (P : Prop) where
  proof : P
  vector : Vec
  satisfied : Certificado vector

structure NegativeCertificate (P : Prop) where
  proof : ¬ P
  vector : Vec
  satisfied : Certificado vector

noncomputable def acceptPositive (P : Prop) (s : ProofRecord P) (v : Vec) :
    Option (PositiveCertificate P) := by
  classical
  exact match s with
  | .notProved c => none
  | .conditional Q h => none
  | .proved h => if hv : Certificado v then some ⟨h,v,hv⟩ else none
  | .refuted h => none

def completeConditional (P Q : Prop) (bridge : Q → P) (h : Q) :
    ProofRecord P := .proved (bridge h)

def NotCertified (v : Vec) : Prop := ¬ Certificado v

def gapVector (v : Vec) (r : Req) : ℕ := 2 - (v r).val

def coordinateSatisfied (v : Vec) (r : Req) : Prop := v r = topo

def coordinateNotSatisfied (v : Vec) (r : Req) : Prop :=
  ¬ coordinateSatisfied v r

theorem coordinate_unknown_not_satisfied (v : Vec) (r : Req)
    (h : v r = 1) : coordinateNotSatisfied v r := by
  unfold coordinateNotSatisfied coordinateSatisfied
  rw [h]
  decide

theorem no_proof_from_record (P : Prop) (c : Cause) :
    extractPositive P (.notProved c) = none := rfl

theorem conditional_not_positive (P Q : Prop) (h : Q → P) :
    extractPositive P (.conditional Q h) = none := rfl

theorem conditional_discharged (P Q : Prop) (bridge : Q → P) (h : Q) :
    extractPositive P (completeConditional P Q bridge h) = some ⟨bridge h⟩ := rfl

theorem refuted_not_positive (P : Prop) (h : ¬ P) :
    extractPositive P (.refuted h) = none := rfl

theorem positive_negative_exclusive (P : Prop)
    (p : PositiveCertificate P) (n : NegativeCertificate P) : False :=
  n.proof p.proof

theorem certified_has_proof (P : Prop) (p : PositiveCertificate P) : P :=
  p.proof

theorem open_top_not_certificate (P : Prop) (c : Cause) :
    acceptPositive P (.notProved c) (fun r => topo) = none := rfl

theorem accept_requires_vector (P : Prop) (p : P) (v : Vec)
    (h : ¬ Certificado v) : acceptPositive P (.proved p) v = none := by
  classical
  simp [acceptPositive, h]

theorem accept_valid (P : Prop) (p : P) (v : Vec)
    (h : Certificado v) : acceptPositive P (.proved p) v = some ⟨p,v,h⟩ := by
  classical
  simp [acceptPositive, h]

theorem zero_gap_iff_satisfied (v : Vec) (r : Req) :
    gapVector v r = 0 ↔ coordinateSatisfied v r := by
  unfold gapVector coordinateSatisfied
  constructor
  · intro h
    apply Fin.ext
    have hv := (v r).isLt
    change (v r).val = 2
    omega
  · intro h
    rw [h]
    decide

-- Join is only a numerical envelope, not a rule for merging certificates.
def envelope (v w : Vec) : Vec := fun r => max (v r) (w r)
def incompleteA : Vec := fun r => if r = .enunciadoFixado then 0 else topo
def incompleteB : Vec := fun r => if r = .semHipoteses then 0 else topo

theorem envelope_can_hide_gaps :
    ¬ Certificado incompleteA ∧ ¬ Certificado incompleteB ∧
      Certificado (envelope incompleteA incompleteB) := by
  refine ⟨nao_bloqueia (r := .enunciadoFixado) (v := incompleteA) (by decide),
    nao_bloqueia (r := .semHipoteses) (v := incompleteB) (by decide), ?_⟩
  intro r
  cases r <;> decide

theorem proved_record_not_truth_of_arbitrary_goal (P : Prop)
    (p : PositiveCertificate P) : distancia p.vector = 0 :=
  (distancia_zero_iff p.vector).mpr p.satisfied

end MCNF.ProvadoClasse

#print axioms MCNF.ProvadoClasse.coordinate_unknown_not_satisfied
#print axioms MCNF.ProvadoClasse.no_proof_from_record
#print axioms MCNF.ProvadoClasse.conditional_not_positive
#print axioms MCNF.ProvadoClasse.conditional_discharged
#print axioms MCNF.ProvadoClasse.refuted_not_positive
#print axioms MCNF.ProvadoClasse.positive_negative_exclusive
#print axioms MCNF.ProvadoClasse.certified_has_proof
#print axioms MCNF.ProvadoClasse.open_top_not_certificate
#print axioms MCNF.ProvadoClasse.accept_requires_vector
#print axioms MCNF.ProvadoClasse.accept_valid
#print axioms MCNF.ProvadoClasse.zero_gap_iff_satisfied
#print axioms MCNF.ProvadoClasse.envelope_can_hide_gaps
#print axioms MCNF.ProvadoClasse.proved_record_not_truth_of_arbitrary_goal
