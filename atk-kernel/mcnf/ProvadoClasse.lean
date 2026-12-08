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
  deriving DecidableEq, Fintype, Repr

inductive Camada where | matematica | kernel
  deriving DecidableEq, Repr

def Req.camada : Req → Camada
  | .enunciadoFixado | .semHipoteses | .quantificadores | .dominio
  | .dependenciasProvadas | .semCircularidade | .teoremaDeclarado => .matematica
  | _ => .kernel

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
