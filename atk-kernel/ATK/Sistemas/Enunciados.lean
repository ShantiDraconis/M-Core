import ATK.Sistemas.Leis
import ATK.Conditional
import ATK.BaezDuarteBridge
import ATK.RiemannConcrete
import ATK.ProducerExactness
import ATK.ModeloPNP

/-!
# Os sete enunciados como sistemas `𝔈 = ⟨𝒟, 𝒩, ℒ, 𝒪, 𝒱, ℐ, Θ, ℛ, 𝒯, 𝒞⟩`

Cada problema vira um `SistemaEnunciado`: domínio, classes numéricas, leis e operadores usados,
coordenadas do vetor de estado, invariantes, parâmetros determinados (ou o que falta determinar),
o resíduo `ℛ` e a proposição `anula` (o resíduo se anula), o produtor `𝒯` e o consumidor terminal
`𝒞` (o enunciado clássico, já fixado no núcleo).

A reformulação só conta como solução do problema clássico com a fidelidade
`Fiel S : S.anula ↔ S.consumidor` aceita pelo kernel. Onde ela sai da definição, está provada
aqui; onde não, fica a obrigação explícita (sem `sorry`, sem axioma) e o estado `PROOF_REQUIRED`.

Nada aqui prova que algum resíduo é nulo: esta etapa só reformula.
-/

open Filter Topology

namespace ATK.Sistemas

/-- Classes numéricas em que o sistema vive. -/
inductive ClasseNumerica
  | natural | inteiro | racional | real | complexo | realEstendido | hiperreal | proposicao
  deriving DecidableEq, Repr

/-- `𝔈 = ⟨𝒟, 𝒩, ℒ, 𝒪, 𝒱, ℐ, Θ, ℛ, 𝒯, 𝒞⟩`. Os campos `anula`, `produtor` e `consumidor` são
proposições Lean; os demais registram, por nome, as peças do núcleo que o sistema usa. -/
structure SistemaEnunciado where
  /-- `𝒟`: domínio matemático. -/
  Dominio : Type
  /-- `𝒩`: classes numéricas estruturadas. -/
  classes : List ClasseNumerica
  /-- `ℒ`: leis e subleis (nomes de teoremas de `ATK.Sistemas.Leis` e do núcleo). -/
  leis : List String
  /-- `𝒪`: operadores e suboperadores. -/
  operadores : List String
  /-- `𝒱`: coordenadas do vetor de estado. -/
  coordenadas : List String
  /-- `ℐ`: invariantes. -/
  invariantes : List String
  /-- `Θ`: parâmetros, cada um com valor exato ou o que falta para determiná-lo. -/
  parametros : List (String × String)
  /-- `ℛ`: o resíduo se anula. -/
  anula : Prop
  /-- `𝒯`: o produtor de testemunhas (o que precisa ser exibido). -/
  produtor : Prop
  /-- `𝒞`: o consumidor terminal (o enunciado clássico). -/
  consumidor : Prop

/-- Fidelidade: a reformulação preserva exatamente o enunciado clássico. -/
def SistemaEnunciado.Fiel (S : SistemaEnunciado) : Prop := S.anula ↔ S.consumidor

/-! ## 1. Riemann: compressão espectral -/

namespace RH

open ATK.Conditional.Riemann

/-- Taxa de compressão do passo `n`: `D (n+1) = (1 − a n) · D n`, com `a n ∈ [0, 1]`. -/
noncomputable def a (n : ℕ) : ℝ := if DN n = 0 then 1 else 1 - DN (n + 1) / DN n

theorem recorrencia (n : ℕ) : DN (n + 1) = (1 - a n) * DN n := by
  unfold a
  split_ifs with h
  · have h1 : DN (n + 1) ≤ DN n := ATK.RiemannConcrete.DN_antitone (Nat.le_succ n)
    have h2 := DN_nonneg (n + 1)
    rw [h] at h1 ⊢
    linarith
  · rw [sub_sub_cancel, div_mul_cancel₀ _ h]

theorem a_mem (n : ℕ) : 0 ≤ a n ∧ a n ≤ 1 := by
  unfold a
  split_ifs with h
  · exact ⟨zero_le_one, le_refl 1⟩
  · have hpos : 0 < DN n := lt_of_le_of_ne (DN_nonneg n) (Ne.symm h)
    have h1 : DN (n + 1) ≤ DN n := ATK.RiemannConcrete.DN_antitone (Nat.le_succ n)
    have h2 := DN_nonneg (n + 1)
    have hq : DN (n + 1) / DN n ≤ 1 := (div_le_one₀ hpos).mpr h1
    have hq0 : 0 ≤ DN (n + 1) / DN n := div_nonneg h2 hpos.le
    constructor <;> linarith

/-- Compressão acumulada divergente anula a obstrução espectral. -/
theorem anula_de_compressao (h : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop) :
    Tendsto DN atTop (𝓝 0) :=
  ATK.Sistemas.Leis.compressao_anula recorrencia (DN_nonneg 0) a_mem h

/-- A mesma anulação, em linguagem hiper-real. -/
theorem anula_iff_infinitesimal :
    Tendsto DN atTop (𝓝 0) ↔ ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      ATK.Sistemas.Leis.Infinitesimal (Hyperreal.ofSeq (DN ∘ g)) :=
  ATK.Sistemas.Leis.tendsto_iff_hyper

def sistema : SistemaEnunciado where
  Dominio := ℕ
  classes := [.natural, .real, .complexo, .hiperreal, .proposicao]
  leis := ["ATK.Sistemas.Leis.compressao_produto", "ATK.Sistemas.Leis.compressao_anula",
    "ATK.Sistemas.Leis.tendsto_iff_hyper", "ATK.BaezDuarteBridge.baezDuarteCriterion"]
  operadores := ["projeção ortogonal em L²(0,∞) sobre span ρ_1..ρ_N", "ínfimo ⨅ c", "Mellin",
    "compressão D ↦ (1 − a) D"]
  coordenadas := ["N (dimensão da aproximação)", "D_N", "a_N", "Σ_{n<N} a_n"]
  invariantes := ["D_N antítona (DN_antitone)", "0 ≤ D_N", "simetria s ↦ 1 − s dos zeros"]
  parametros := [("D_0", "1 (‖χ‖² em L²(0,∞))"),
    ("a_n", "1 − D_{n+1}/D_n se D_n ≠ 0, senão 1; em [0, 1] (a_mem)"),
    ("Σ a_n", "indeterminado: divergência é o produtor")]
  anula := Tendsto DN atTop (𝓝 0)
  produtor := Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop
  consumidor := RiemannHypothesis

/-- Fidelidade, lado provado: anulação ⇒ RH (Nyman–Beurling–Báez-Duarte, no núcleo). -/
theorem fiel_mp : sistema.anula → sistema.consumidor :=
  ATK.BaezDuarteBridge.baezDuarteCriterion

/-- O produtor implica o consumidor clássico. -/
theorem consumidor_de_produtor : sistema.produtor → sistema.consumidor :=
  fun h => fiel_mp (anula_de_compressao h)

/-- Obrigação: o lado RH ⇒ anulação (PROOF_REQUIRED). -/
def FielReciproca : Prop := sistema.consumidor → sistema.anula

end RH

/-! ## 2. Beal: incompatibilidade diofantina -/

namespace Beal

open ATK.Conditional.Beal

/-- Configuração admissível: `A^x + B^y = C^z`, bases positivas, expoentes `> 2`. -/
def Admissivel (A B C x y z : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 2 < x ∧ 2 < y ∧ 2 < z ∧ A ^ x + B ^ y = C ^ z

def sistema : SistemaEnunciado where
  Dominio := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  classes := [.natural, .proposicao]
  leis := ["ATK.Conditional.Beal.one_lt_gcd_iff"]
  operadores := ["mdc", "radical", "valoração p-ádica", "potência perfeita"]
  coordenadas := ["A", "B", "C", "x", "y", "z", "mdc(A, B, C)"]
  invariantes := ["rad(g) > 1 ⇔ g > 1 para g ≥ 1", "simetria A ↔ B"]
  parametros := [("expoentes", "x, y, z ≥ 3"), ("resíduo", "configurações admissíveis primitivas (mdc = 1)")]
  anula := ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Nat.gcd A (Nat.gcd B C)
  produtor := ∀ A B C x y z : ℕ, Admissivel A B C x y z → Nat.gcd A (Nat.gcd B C) ≠ 1
  consumidor := BealConjectureClassical

theorem fiel : sistema.Fiel := by
  show (∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Nat.gcd A (Nat.gcd B C)) ↔ BealConjectureClassical
  constructor
  · intro h A B C x y z hA hB hC hx hy hz he
    exact (one_lt_gcd_iff hA).mp (h A B C x y z hA hB hC hx hy hz he)
  · intro h A B C x y z hA hB hC hx hy hz he
    exact (one_lt_gcd_iff hA).mpr (h A B C x y z hA hB hC hx hy hz he)

end Beal

/-! ## 3. Navier–Stokes: equilíbrio de enstrofia -/

namespace NS

open ATK.Conditional.NavierStokes

/-- O sistema sobre um modelo `M`. O balanço `dE/dt = 2V − 2νD` é o da enstrofia
`E = ‖ω‖²`: `V = ∫ ω · S ω` (estiramento de vórtices), `D = ‖∇ω‖²`. Para a energia cinética
`½‖u‖²` de Navier–Stokes incompressível sem força, o balanço é `d/dt ½‖u‖² = −ν‖∇u‖²`
(o termo trilinear se anula). -/
def sistema (M : NSModel.{0}) : SistemaEnunciado where
  Dominio := M.Data
  classes := [.real, .realEstendido, .proposicao]
  leis := ["ATK.Conditional.NavierStokes.ns_conditional"]
  operadores := ["∇", "rot", "Leray–Helmholtz", "Laplaciano ν Δ"]
  coordenadas := ["u", "p", "ω", "E = ‖ω‖²", "V = ∫ω·Sω", "D = ‖∇ω‖²"]
  invariantes := ["div u = 0", "d/dt ½‖u‖² = −ν‖∇u‖²"]
  parametros := [("ν", "> 0, livre"), ("balanço", "dE/dt = 2V − 2νD (enstrofia)")]
  anula := EnstrophyAPrioriBound M
  produtor := EnstrophyAPrioriBound M
  consumidor := ClayStatementA M

/-- Fidelidade, lado provado sob o critério de explosão (ponte B3). -/
theorem fiel_mp {M : NSModel.{0}} (hB3 : EnstrophyBlowupCriterion M) :
    (sistema M).anula → (sistema M).consumidor :=
  fun h => ns_conditional hB3 h

/-- Obrigação: a fidelidade completa (PROOF_REQUIRED). -/
def FielCompleta (M : NSModel.{0}) : Prop := (sistema M).Fiel

end NS

/-! ## 4. P vs NP: complexidade e compressão informacional -/

namespace PNP

open ATK.Conditional.PvsNP

def sistema : SistemaEnunciado where
  Dominio := ATK.ModeloPNP.modeloPNP.Lang
  classes := [.natural, .realEstendido, .proposicao]
  leis := ["ATK.ProducerExactness.pnp_separate_exact", "ATK.Sistemas.Leis.expoente"]
  operadores := ["redução polinomial", "verificador", "Γ(T) = limsup log T(n) / log n"]
  coordenadas := ["n (tamanho)", "T_A(n)", "Γ(A)"]
  invariantes := ["P ⊆ NP", "fecho de P por redução"]
  parametros := [("Γ(A) para A que decide SAT", "indeterminado; P = NP ⇔ algum Γ(A) < ∞ (obrigação ExpoentePolinomial)")]
  anula := SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  produtor := SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  consumidor := PneNP ATK.ModeloPNP.modeloPNP

theorem fiel : sistema.Fiel := ATK.ProducerExactness.pnp_separate_exact.symm

end PNP

/-! ## 5. Hodge: decomposição geométrica e algébrica -/

namespace Hodge

open ATK.Conditional.Hodge

/-- `ℛ_H(X, p)`: classes de Hodge fora da imagem do mapa de ciclo (o quociente `Hdg^p / Im cl^p`
no caso conjuntista). -/
def residuo (M : HodgeModel.{0, 0}) (X : M.Variety) (p : ℕ) : Set (M.Class X p) :=
  {α | M.IsHodge α ∧ ¬ M.IsAlgebraic α}

def sistema (M : HodgeModel.{0, 0}) : SistemaEnunciado where
  Dominio := M.Variety
  classes := [.racional, .complexo, .proposicao]
  leis := ["ATK.Sistemas.Leis.defeito_vazio_iff"]
  operadores := ["mapa de ciclo cl^p", "projeção de Hodge", "decomposição (p, q)"]
  coordenadas := ["X", "p", "dim X"]
  invariantes := ["casos conhecidos p ≤ 1 e p ≥ dim X − 1"]
  parametros := [("p", "codimensões do meio 2 ≤ p ≤ dim X − 2 em aberto")]
  anula := ∀ X, M.SmoothProjective X → ∀ p, residuo M X p = ∅
  produtor := ∀ X, M.SmoothProjective X → ∀ p, residuo M X p = ∅
  consumidor := HodgeConjectureClassical M

theorem fiel (M : HodgeModel.{0, 0}) : (sistema M).Fiel := by
  show (∀ X, M.SmoothProjective X → ∀ p, residuo M X p = ∅) ↔ HodgeConjectureClassical M
  unfold HodgeConjectureClassical residuo
  constructor
  · intro h X hX p α hα
    exact (ATK.Sistemas.Leis.defeito_vazio_iff (fun α : M.Class X p => M.IsHodge α)
      (fun α => M.IsAlgebraic α)).mp (h X hX p) α hα
  · intro h X hX p
    exact (ATK.Sistemas.Leis.defeito_vazio_iff (fun α : M.Class X p => M.IsHodge α)
      (fun α => M.IsAlgebraic α)).mpr (h X hX p)

end Hodge

/-! ## 6. BSD: correspondência aritmético-analítica -/

namespace BSD

open ATK.Conditional.BSD

/-- `Δ_rank(E) = |ord_{s=1} L(E, s) − rank E(ℚ)|`. -/
def defeitoPosto (M : BSDModel.{0}) (E : M.Curve) : ℕ :=
  ((M.analyticRank E : ℤ) - M.rank E).natAbs

def sistema (M : BSDModel.{0}) : SistemaEnunciado where
  Dominio := M.Curve
  classes := [.natural, .real, .complexo, .proposicao]
  leis := ["ATK.Sistemas.Leis.defeito_nat_zero_iff"]
  operadores := ["L(E, s)", "ord_{s=1}", "altura de Néron–Tate", "Selmer", "regulador"]
  coordenadas := ["rank E(ℚ)", "ord_{s=1} L(E, s)", "Δ_rank", "Ш", "Reg", "Tamagawa"]
  invariantes := ["GZK: ord ≤ 1 ⇒ Δ_rank = 0 (ponte B6)"]
  parametros := [("Δ_rank", "0 exigido para toda E"), ("fórmula forte", "RefinedFormula E")]
  anula := (∀ E, defeitoPosto M E = 0) ∧ ∀ E, M.RefinedFormula E
  produtor := (∀ E, defeitoPosto M E = 0) ∧ ∀ E, M.RefinedFormula E
  consumidor := BSDFull M

theorem fiel_posto (M : BSDModel.{0}) : (∀ E, defeitoPosto M E = 0) ↔ BSDRank M := by
  unfold defeitoPosto
  exact (forall_congr' fun E => ATK.Sistemas.Leis.defeito_nat_zero_iff _ _).trans (bsdRank_iff_eq M).symm

theorem fiel (M : BSDModel.{0}) : (sistema M).Fiel := by
  show ((∀ E, defeitoPosto M E = 0) ∧ ∀ E, M.RefinedFormula E) ↔ BSDFull M
  unfold BSDFull
  exact and_congr (fiel_posto M) Iff.rfl

end BSD

/-! ## 7. Yang–Mills: estabilidade quântica e espectral -/

namespace YM

open ATK.Conditional.YangMills

def sistema (M : YMModel.{0, 0, 0}) : SistemaEnunciado where
  Dominio := M.Group
  classes := [.real, .proposicao]
  leis := ["ATK.Sistemas.Leis.lacuna", "ATK.Sistemas.Leis.lacuna_pos"]
  operadores := ["H (hamiltoniano)", "σ(H)", "Δ = inf (σ(H) ∖ {0})", "reconstrução OS"]
  coordenadas := ["G", "campo A", "curvatura F", "Δ_YM"]
  invariantes := ["invariância de gauge", "axiomas OS"]
  parametros := [("Δ_YM", "> 0 exigido; ligação do modelo ao espectro de H em aberto (L5)")]
  anula := ∀ G, M.CompactSimple G → ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ
  produtor := ∀ G, M.CompactSimple G → ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ
  consumidor := ClayYMClassical M

theorem fiel (M : YMModel.{0, 0, 0}) : (sistema M).Fiel := Iff.rfl

end YM

end ATK.Sistemas

#print axioms ATK.Sistemas.RH.recorrencia
#print axioms ATK.Sistemas.RH.a_mem
#print axioms ATK.Sistemas.RH.anula_de_compressao
#print axioms ATK.Sistemas.RH.anula_iff_infinitesimal
#print axioms ATK.Sistemas.RH.fiel_mp
#print axioms ATK.Sistemas.RH.consumidor_de_produtor
#print axioms ATK.Sistemas.Beal.fiel
#print axioms ATK.Sistemas.NS.fiel_mp
#print axioms ATK.Sistemas.PNP.fiel
#print axioms ATK.Sistemas.Hodge.fiel
#print axioms ATK.Sistemas.BSD.fiel_posto
#print axioms ATK.Sistemas.BSD.fiel
#print axioms ATK.Sistemas.YM.fiel
