import ATK.Coexistencia
import ATK.Veritas

/-!
# Operador residual, vetor 𝐑 dos sete problemas e a tabela de quatro estados

* Um residual não negativo `R` dá as duas polaridades `𝟙_{0}(R)` (prova) e `𝟙_{(0,∞)}(R)` (refutação), e
  `𝟙_{0}(R) + 𝟙_{(0,∞)}(R) = 1` (`particao`). **Esse lema é trivial e não fecha nada**: vale para qualquer
  residual, inclusive um sem relação com o problema. Só fecha a linha `i` uma prova nomeada de
  `Rᵢ = 0 ↔ Pᵢ` (`Fidelidade`) junto com uma testemunha de `Rᵢ = 0` ou de `Rᵢ > 0` (`Testemunha`).
* `𝐑 = (R_RH, R_NS, R_YM, R_Hodge, R_BSD, R_PNP, R_Beal)` e a matriz `𝔆(𝐑)` com as 14 polaridades.
* FINAL_ROOT_MATH certificado: para cada linha, se há prova certificada e se há refutação certificada;
  a tabela (0,0) indeterminado, (1,0) provado, (0,1) refutado, (1,1) conflito a investigar, ligada à camada
  FDE (`ShantiDraconis.Veritas.Ev`: Nada, V, F, Ambos). (1,1) preserva as duas evidências para auditoria e
  nunca é fechamento clássico: com fidelidade, as duas testemunhas juntas dão `False` (`conflito_inconsistente`).

O tipo dos valores é abstrato (`Residual`), para compilar só com o núcleo; em ℝ≥0, `zero r := r = 0` e
`pos r := 0 < r`.
-/

namespace ATK.Coexistencia.Residual

open ATK.Coexistencia ShantiDraconis.Veritas

universe u

/-- Valores de um residual não negativo: cada valor é zero ou positivo, nunca os dois. -/
structure Residual where
  V : Type u
  zero : V → Prop
  pos : V → Prop
  total : ∀ r, zero r ∨ pos r
  excl : ∀ r, zero r → pos r → False

variable {S : Residual.{u}}

open Classical in
/-- 𝟙_{0}(R): polaridade de prova. -/
noncomputable def indProva (r : S.V) : Nat := if S.zero r then 1 else 0

open Classical in
/-- 𝟙_{(0,∞)}(R): polaridade de refutação. -/
noncomputable def indRefutacao (r : S.V) : Nat := if S.pos r then 1 else 0

/-- 𝟙_{0}(R) + 𝟙_{(0,∞)}(R) = 1. Trivial: não decide nada sobre o problema. -/
theorem particao (r : S.V) : indProva r + indRefutacao r = 1 := by
  unfold indProva indRefutacao
  rcases S.total r with h | h
  · have : ¬ S.pos r := fun hp => S.excl r h hp
    simp [h, this]
  · have : ¬ S.zero r := fun hz => S.excl r hz h
    simp [h, this]

/-- Um residual de valor `r` como coexistência: obstrução = `r > 0`. -/
def coexistencia (S : Residual.{u}) (r : S.V) : Coexistencia.{0} := deEnunciado (S.zero r)

/-- Fidelidade de `Rᵢ`: `Rᵢ = 0 ↔ Pᵢ`. É obrigação de cada linha (PROOF_REQUIRED), não sai da estrutura. -/
def Fidelidade (S : Residual.{u}) (r : S.V) (P : Prop) : Prop := S.zero r ↔ P

/-- Testemunha da linha: `Rᵢ = 0` ou `Rᵢ > 0`, como dado. -/
inductive Testemunha (S : Residual.{u}) (r : S.V) : Type
  | zero : S.zero r → Testemunha S r
  | pos : S.pos r → Testemunha S r

/-- Só fidelidade + testemunha resolvem `Pᵢ`, nas duas polaridades. -/
def resolve {S : Residual.{u}} {r : S.V} {P : Prop} (f : Fidelidade S r P) :
    Testemunha S r → ATK.ClosureLinks.Outcome P
  | .zero h => .proved (f.mp h)
  | .pos h => .refuted (fun p => S.excl r (f.mpr p) h)

/-- 𝐑: os sete residuais (ordem RH, NS, YM, Hodge, BSD, PNP, Beal). -/
structure Vetor where
  S : Fin 7 → Residual.{u}
  R : (i : Fin 7) → (S i).V

/-- 𝔆(𝐑): a matriz 7 × 2 das 14 polaridades (coluna 0 = prova, coluna 1 = refutação). -/
noncomputable def matriz (v : Vetor.{u}) : Fin 7 → Fin 2 → Nat :=
  fun i j => if j = 0 then indProva (v.R i) else indRefutacao (v.R i)

theorem matriz_linha (v : Vetor.{u}) (i : Fin 7) : matriz v i 0 + matriz v i 1 = 1 := by
  simp only [matriz, show ¬ ((1 : Fin 2) = 0) from by decide, ite_false]
  exact particao (v.R i)

/-- Estado certificado de uma linha: o que o kernel certificou de cada polaridade. -/
inductive Estado
  | indeterminado | provado | refutado | conflito
  deriving DecidableEq, Repr

def estado : Bool → Bool → Estado
  | false, false => .indeterminado
  | true, false => .provado
  | false, true => .refutado
  | true, true => .conflito

/-- A mesma tabela na camada FDE: Nada, V, F, Ambos. -/
def fde : Bool → Bool → Ev
  | false, false => ShantiDraconis.Veritas.Nada
  | true, false => ShantiDraconis.Veritas.V
  | false, true => ShantiDraconis.Veritas.F
  | true, true => ShantiDraconis.Veritas.Ambos

theorem fde_conflito : fde true true = ShantiDraconis.Veritas.Ambos := rfl
theorem estado_conflito : estado true true = .conflito := rfl

/-- Com fidelidade, prova e refutação certificadas da mesma linha são inconsistentes: o estado (1,1) é só
para auditoria e nunca fecha a linha. -/
theorem conflito_inconsistente {S : Residual.{u}} {r : S.V} {P : Prop} (f : Fidelidade S r P)
    (hp : S.zero r) (hr : S.pos r) : False := by
  have _ := f
  exact S.excl r hp hr

/-- FINAL_ROOT_MATH certificado: (Eᵢ, Wᵢ⁺, Wᵢ⁻) para as sete linhas, com as certificações como booleanos. -/
structure FinalRootCertificado where
  certProva : Fin 7 → Bool
  certRefutacao : Fin 7 → Bool

def FinalRootCertificado.estados (c : FinalRootCertificado) : Fin 7 → Estado :=
  fun i => estado (c.certProva i) (c.certRefutacao i)

/-- O estado atual registrado: nenhuma linha com prova nem refutação certificada. -/
def atual : FinalRootCertificado := ⟨fun _ => false, fun _ => false⟩

theorem atual_indeterminado : ∀ i, atual.estados i = .indeterminado := fun _ => rfl

end ATK.Coexistencia.Residual

#print axioms ATK.Coexistencia.Residual.particao
#print axioms ATK.Coexistencia.Residual.resolve
#print axioms ATK.Coexistencia.Residual.matriz_linha
#print axioms ATK.Coexistencia.Residual.conflito_inconsistente
#print axioms ATK.Coexistencia.Residual.atual_indeterminado
