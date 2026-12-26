import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Yang–Mills: a correspondência fixada pelos axiomas de Osterwalder–Schrader

Decisão de enunciado do titular (22/12/2026): "corresponde a Yang–Mills" é fixado pela forma
euclidiana. Uma teoria quântica de Yang–Mills com grupo `G` é uma família de funções de Schwinger
`Sₙ` em `ℝ⁴` que

1. é o **limite contínuo** das funções de correlação da teoria de rede de Wilson com grupo `G`
   (medida de Haar nos elos, ação de plaquetas), para o observável invariante de calibre
   `Oₓ = Σ_{μ<ν} (1 − Re tr U_{μν}(x)/N)`, análogo de rede de `tr F²`;
2. satisfaz os axiomas de Osterwalder–Schrader: OS0 (temperança: cada `Sₙ` é contínua no espaço de
   Schwartz, embutido no tipo), OS1 (invariância euclidiana), OS2 (positividade por reflexão),
   OS3 (simetria);
3. é **não gaussiana** (algum cumulante de ordem `≥ 3` não se anula);
4. tem **lacuna de massa** `Δ > 0` na forma euclidiana: decaimento exponencial das correlações
   truncadas sob translação no tempo (OS4 com taxa `Δ`).

O grupo de calibre compacto simples é um subgrupo fechado, conexo e não abeliano de `U(N)` sem
subgrupo normal fechado conexo próprio não trivial. Pelo teorema de Cartan, um subgrupo fechado de
`U(N)` é um grupo de Lie, e para um grupo de Lie compacto conexo essa condição equivale à álgebra
de Lie ser simples.

Ponte com `ATK.YMOficial.YMNucleo` (forma de Wightman): é o teorema de reconstrução de
Osterwalder–Schrader, mais a passagem de `G` à sua álgebra de Lie. Fica registrada como obrigação
(PROOF_REQUIRED) no inventário, não assumida aqui.
-/

open MeasureTheory Filter Topology

namespace ATK.YMOS

/-! ## Espaço euclidiano e funções de Schwinger -/

/-- `ℝ⁴` euclidiano. -/
abbrev EE := EuclideanSpace ℝ (Fin 4)

/-- Configurações de `n` pontos. -/
abbrev Conf (n : ℕ) := Fin n → EE

/-- Funções-teste reais de Schwartz em `n` pontos. -/
abbrev Teste (n : ℕ) := SchwartzMap (Conf n) ℝ

/-- Uma família de funções de Schwinger. OS0 (temperança) está no tipo: cada `S n` é um funcional
linear contínuo no espaço de Schwartz. -/
structure Schwinger where
  S : (n : ℕ) → Teste n →L[ℝ] ℝ

/-- Reflexão do tempo `θ(x⁰, x⃗) = (−x⁰, x⃗)`. -/
noncomputable def theta (x : EE) : EE := x - (2 * x 0) • EuclideanSpace.single 0 1

/-- Translação no tempo por `t`. -/
noncomputable def tempo (t : ℝ) (x : EE) : EE := x + t • EuclideanSpace.single 0 1

/-- OS1: invariância euclidiana (rotações ortogonais e translações). -/
def OS1 (W : Schwinger) : Prop :=
  ∀ (n : ℕ) (f g : Teste n) (R : EE ≃ₗᵢ[ℝ] EE) (b : EE),
    (∀ x, g x = f (fun i => R (x i) + b)) → W.S n g = W.S n f

/-- OS3: simetria sob permutação dos pontos. -/
def OS3 (W : Schwinger) : Prop :=
  ∀ (n : ℕ) (f g : Teste n) (σ : Equiv.Perm (Fin n)), (∀ x, g x = f (x ∘ σ)) → W.S n g = W.S n f

/-- Suporte no tempo positivo. -/
def TempoPositivo {n : ℕ} (f : Teste n) : Prop := ∀ x, f x ≠ 0 → ∀ i, 0 < (x i) 0

/-- OS2: positividade por reflexão. Para funções-teste `fᵢ` com suporte no tempo positivo e
`hᵢⱼ(x, y) = fᵢ(θx) fⱼ(y)`, a matriz `S(hᵢⱼ)` é positiva. -/
def OS2 (W : Schwinger) : Prop :=
  ∀ (m : ℕ) (k : Fin m → ℕ) (f : ∀ j, Teste (k j)), (∀ j, TempoPositivo (f j)) →
    ∀ (c : Fin m → ℝ) (h : ∀ i j, Teste (k i + k j)),
      (∀ i j x, h i j x =
        f i (fun a => theta (x (Fin.castAdd (k j) a))) * f j (fun b => x (Fin.natAdd (k i) b))) →
      0 ≤ ∑ i, ∑ j, c i * c j * W.S _ (h i j)

/-- Lacuna de massa euclidiana `Δ` (OS4 com taxa): as correlações truncadas decaem como
`e^{−Δt}` sob translação no tempo. -/
def GapEuclidiano (W : Schwinger) (Δ : ℝ) : Prop :=
  ∀ (k l : ℕ) (f : Teste k) (g : Teste l), ∃ C : ℝ, ∀ (t : ℝ), 0 ≤ t → ∀ h : Teste (k + l),
    (∀ x, h x = f (fun a => x (Fin.castAdd l a)) *
      g (fun b => tempo (-t) (x (Fin.natAdd k b)))) →
    |W.S (k + l) h - W.S k f * W.S l g| ≤ C * Real.exp (-Δ * t)

/-! ## Não gaussianidade -/

/-- Cumulantes a partir dos momentos: `κₙ = Mₙ − Σ_{k<n} C(n−1, k−1) κₖ M_{n−k}`. -/
noncomputable def cumulante (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => M (n + 1) - ∑ k : Fin n, (Nat.choose n k : ℝ) * cumulante M ((k : ℕ) + 1) * M (n - k)
decreasing_by omega

/-- Momentos de `φ(f)`: `Mₙ = Sₙ(f ⊗ ⋯ ⊗ f)`, com a potência tensorial dada pontualmente. -/
def Momentos (W : Schwinger) (f : Teste 1) (M : ℕ → ℝ) : Prop :=
  ∀ n, ∃ h : Teste n, (∀ x, h x = ∏ i, f (fun _ => x i)) ∧ M n = W.S n h

/-- **Não gaussiana**: para algum `f`, algum cumulante de ordem `≥ 3` de `φ(f)` não se anula. -/
def NaoGaussiana (W : Schwinger) : Prop :=
  ∃ (f : Teste 1) (M : ℕ → ℝ), Momentos W f M ∧ ∃ n, 3 ≤ n ∧ cumulante M n ≠ 0

/-! ## O grupo de calibre -/

/-- `U(N)`. -/
abbrev UN (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- Grupo de calibre compacto simples: subgrupo fechado e conexo de `U(N)`, não abeliano, sem
subgrupo normal fechado conexo próprio não trivial. -/
def CompactoSimples {N : ℕ} (G : Subgroup (UN N)) : Prop :=
  IsClosed (G : Set (UN N)) ∧ IsConnected (G : Set (UN N)) ∧
    (∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g) ∧
    ∀ H : Subgroup (UN N), H ≤ G → (∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) →
      IsClosed (H : Set (UN N)) → IsConnected (H : Set (UN N)) → H = ⊥ ∨ H = G

/-! ## A teoria de rede de Wilson -/

/-- Toro `(ℤ/(L+1))⁴`. -/
abbrev Sitio (L : ℕ) := Fin 4 → Fin (L + 1)

/-- Vetor unitário na direção `μ`. -/
def e {L : ℕ} (μ : Fin 4) : Sitio L := Pi.single μ 1

/-- Configuração de calibre: um elemento de `G` em cada elo `(x, μ)`. -/
abbrev Calibre {N : ℕ} (G : Subgroup (UN N)) (L : ℕ) := Sitio L × Fin 4 → G

/-- Holonomia da plaqueta `(x, μ, ν)`. -/
def plaqueta {N : ℕ} {G : Subgroup (UN N)} {L : ℕ} (U : Calibre G L) (x : Sitio L) (μ ν : Fin 4) :
    G :=
  U (x, μ) * U (x + e μ, ν) * (U (x + e ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- `Re tr` da matriz unitária. -/
noncomputable def retr {N : ℕ} {G : Subgroup (UN N)} (g : G) : ℝ :=
  (Matrix.trace (((g : UN N) : Matrix (Fin N) (Fin N) ℂ))).re

/-- Densidade de ação no sítio `x`: `Oₓ = Σ_{μ<ν} (1 − Re tr U_{μν}(x)/N)`, análogo de rede de
`tr F²`, invariante de calibre. -/
noncomputable def densidade {N : ℕ} {G : Subgroup (UN N)} {L : ℕ} (U : Calibre G L)
    (x : Sitio L) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then 1 - retr (plaqueta U x μ ν) / N else 0

/-- Ação de Wilson com acoplamento `β`. -/
noncomputable def acao {N : ℕ} {G : Subgroup (UN N)} {L : ℕ} (β : ℝ) (U : Calibre G L) : ℝ :=
  β * ∑ x, densidade U x

/-- Valor esperado de Gibbs sob a medida produto `μ^{elos}` com peso `e^{−S_β}`. -/
noncomputable def esperanca {N : ℕ} {G : Subgroup (UN N)} (μ : Measure G) (L : ℕ) (β : ℝ)
    (F : Calibre G L → ℝ) : ℝ :=
  (∫ U : Calibre G L, F U * Real.exp (-acao β U) ∂(Measure.pi fun _ => μ)) /
    ∫ U : Calibre G L, Real.exp (-acao β U) ∂(Measure.pi fun _ => μ)

/-- Função de correlação de rede `⟨O_{x₁} ⋯ O_{xₙ}⟩`. -/
noncomputable def correlacao {N : ℕ} {G : Subgroup (UN N)} (μ : Measure G) (L : ℕ) (β : ℝ)
    {n : ℕ} (x : Fin n → Sitio L) : ℝ :=
  esperanca μ L β fun U => ∏ i, densidade U (x i)

/-- Posição do sítio `x` em `ℝ⁴`, com espaçamento `a` e o toro centrado na origem. -/
noncomputable def posicao {L : ℕ} (a : ℝ) (x : Sitio L) : EE :=
  WithLp.toLp 2 fun μ => a * ((x μ : ℕ) : ℝ) - a * (L : ℝ) / 2

/-- `Sₙ` de rede contra uma função-teste, com renormalização de campo `Z`:
`a^{4n} Zⁿ Σₓ ⟨O_{x₁}⋯O_{xₙ}⟩ f(a x)`. -/
noncomputable def schwingerRede {N : ℕ} {G : Subgroup (UN N)} (μ : Measure G) (L : ℕ)
    (a β Z : ℝ) (n : ℕ) (f : Teste n) : ℝ :=
  a ^ (4 * n) * Z ^ n * ∑ x : Fin n → Sitio L, correlacao μ L β x * f (fun i => posicao a (x i))

/-- **A correspondência**: `W` é limite contínuo da teoria de rede de Wilson com grupo `G`, para
alguma escolha de espaçamentos `aⱼ → 0`, volumes `aⱼ(Lⱼ+1) → ∞`, acoplamentos `βⱼ` e
renormalizações `Zⱼ`. -/
def LimiteContinuo {N : ℕ} {G : Subgroup (UN N)} (μ : Measure G) (W : Schwinger) : Prop :=
  ∃ (a β Z : ℕ → ℝ) (L : ℕ → ℕ), (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun j => a j * ((L j : ℝ) + 1)) atTop atTop ∧
    ∀ (n : ℕ) (f : Teste n),
      Tendsto (fun j => schwingerRede μ (L j) (a j) (β j) (Z j) n f) atTop (𝓝 (W.S n f))

/-! ## O enunciado -/

/-- **Yang–Mills (forma de Osterwalder–Schrader)**: para todo grupo de calibre compacto simples
`G ≤ U(N)` e a medida de Haar de probabilidade em `G`, existe uma família de funções de Schwinger
que é limite contínuo da teoria de rede de Wilson com grupo `G`, satisfaz OS0–OS3, é não gaussiana
e tem lacuna de massa euclidiana `Δ > 0`. -/
def YM_OS : Prop :=
  ∀ (N : ℕ) (G : Subgroup (UN N)), CompactoSimples G →
    ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      ∃ W : Schwinger, LimiteContinuo μ W ∧ OS1 W ∧ OS2 W ∧ OS3 W ∧ NaoGaussiana W ∧
        ∃ Δ : ℝ, 0 < Δ ∧ GapEuclidiano W Δ

/-! ## Testes -/

/-- Na configuração trivial `U ≡ 1` a densidade de ação é zero. -/
theorem densidade_um {N : ℕ} (hN : 0 < N) {G : Subgroup (UN N)} {L : ℕ} (x : Sitio L) :
    densidade (fun _ => (1 : G) : Calibre G L) x = 0 := by
  have h1 : retr (1 : G) = N := by simp [retr, Matrix.trace_one]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [densidade, plaqueta, h1, hN']

/-! ## Cada cláusula é necessária -/

/-- A família nula. -/
noncomputable def nula : Schwinger := ⟨fun _ => 0⟩

theorem nula_OS1 : OS1 nula := fun _ _ _ _ _ _ => rfl
theorem nula_OS3 : OS3 nula := fun _ _ _ _ _ => rfl

theorem nula_OS2 : OS2 nula := by
  intro m k f _ c h _
  simp [nula]

theorem nula_gap (Δ : ℝ) : GapEuclidiano nula Δ := by
  intro k l f g
  refine ⟨0, fun t _ h _ => ?_⟩
  simp [nula]

theorem cumulante_zero (n : ℕ) : cumulante (fun _ => 0) n = 0 := by
  cases n with
  | zero => rw [cumulante]
  | succ n =>
    rw [cumulante]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]

/-- A família nula satisfaz OS1–OS3 e a lacuna para todo `Δ`, mas é gaussiana: a cláusula de não
gaussianidade é necessária. -/
theorem nula_gaussiana : ¬ NaoGaussiana nula := by
  rintro ⟨f, M, hM, n, _, hn⟩
  have : M = fun _ => 0 := by
    funext k
    obtain ⟨h, _, hh⟩ := hM k
    simpa [nula] using hh
  exact hn (by rw [this]; exact cumulante_zero n)

end ATK.YMOS

#print axioms ATK.YMOS.densidade_um
#print axioms ATK.YMOS.nula_OS1
#print axioms ATK.YMOS.nula_OS2
#print axioms ATK.YMOS.nula_OS3
#print axioms ATK.YMOS.nula_gap
#print axioms ATK.YMOS.cumulante_zero
#print axioms ATK.YMOS.nula_gaussiana
