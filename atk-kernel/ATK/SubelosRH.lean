import ATK.ZerosTruncados
import ATK.NecessidadeRH
import ATK.RiemannConcrete
import ATK.ZetaRegiao

/-!
# Subelos de RH: decomposição do elo residual em partes estritamente mais fracas

O lema `ATK.MapaLacunas.sem_elo_estritamente_mais_fraco` impede um elo único estritamente mais
fraco que RH. O que é possível é decompor RH numa família `Gⱼ` com `(∀ j, Gⱼ) ↔ RH`, em que cada
`Gⱼ` é consequência de RH (`RH → Gⱼ`) e alguns `Gⱼ` estão provados. Três famílias:

1. **Semiplanos** `Z σ₀`: `ζ` sem zeros em `Re s ≥ σ₀`. `Z 1` é teorema (Mathlib); `Z` é monótona;
   `RH ↔ ∀ σ₀ > 1/2, Z σ₀` (`rh_iff_Z`, pelo espelho `s ↦ 1 − s` da equação funcional).
2. **Alturas** `RHAte T`: zeros na faixa com `|Im s| ≤ T` estão na linha. `RH ↔ ∀ T, RHAte T`.
   `RHAte T` para `T < 14` exige localizar o primeiro zero no kernel (hoje só por Arb).
   (Já existia em `ATK.ZetaRetangulo`: `riemann_iff_ate`, `riemannAte_raiz` para `T = √3/2`.)
3. **Larguras** `Largura f`: todo zero tem `Re s < 1 − f(Im s)`. `RH ↔ ∀ f < 1/2, Largura f`
   (`rh_iff_largura`); provado para `f(t) = 1/(256·(9+4|t|)⁴·(3+3|t|))` (`largura_c`, de
   `ATK.ZetaRegiao.faixa_estreitada`).
4. **Rota suavizada**: `SuaveLog C` (`‖r_N‖² ≤ C/ln N` para os coeficientes `μ(k)(1 − ln k/ln N)`)
   implica RH (`rh_de_suaveLog`). É suficiente, não decomposição; estado CONVERGING (certificado
   até `N = 10⁴`, `‖r_N‖²·ln N` em 0,43 e ainda caindo).
5. **Limiares** `E ε`: `∃ N, D_N < ε`. Como `D_N` é decrescente e `≥ 0`, `RH ↔ ∀ ε > 0, E ε`
   (`rh_iff_E`); `E ε` está provado para `ε > 1` (`E_maior_que_um`).
-/

open Complex Filter Topology
open ATK.Conditional.Riemann

namespace ATK.SubelosRH

/-! ## 1. Semiplanos livres de zeros -/

/-- `ζ` não tem zero em `Re s ≥ σ₀`. -/
def Z (σ₀ : ℝ) : Prop := ∀ s : ℂ, σ₀ ≤ s.re → riemannZeta s ≠ 0

/-- Subelo provado: o semiplano `Re s ≥ 1`. -/
theorem Z_um : Z 1 := fun _ hs => riemannZeta_ne_zero_of_one_le_re hs

theorem Z_mono {a b : ℝ} (hab : a ≤ b) (ha : Z a) : Z b := fun s hs => ha s (hab.trans hs)

/-- Um zero na faixa crítica tem o espelho `1 − s` também como zero. -/
theorem zero_espelho {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : ∀ n : ℕ, s ≠ -n := by
    rintro n rfl
    simp at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs' : s ≠ 1 := by rintro rfl; simp at h1
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]

/-- Cada `Z σ₀` com `σ₀ > 1/2` é consequência de RH. -/
theorem Z_de_rh (h : RiemannHypothesis) {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) : Z σ₀ := by
  intro s hs hz
  have hrh := ATK.ZerosTruncados.naoRH_iff.not.mp (not_not.mpr h)
  apply hrh
  have h1 : s.re < 1 := lt_of_not_ge fun h1 => riemannZeta_ne_zero_of_one_le_re h1 hz
  exact ⟨s, hz, by linarith, h1, by linarith⟩

/-- **RH ↔ todos os semiplanos `Re s ≥ σ₀`, `σ₀ > 1/2`, livres de zeros.** -/
theorem rh_iff_Z : RiemannHypothesis ↔ ∀ σ₀ : ℝ, 1 / 2 < σ₀ → Z σ₀ := by
  refine ⟨fun h σ₀ hσ => Z_de_rh h hσ, fun h => ?_⟩
  by_contra hn
  obtain ⟨s, hz, h0, h1, hre⟩ := ATK.ZerosTruncados.naoRH_iff.mp hn
  rcases lt_or_gt_of_ne hre with hl | hg
  · exact h (1 - s).re (by simp; linarith) (1 - s) le_rfl (zero_espelho hz h0 h1)
  · exact h s.re hg s le_rfl hz

/-! ## 2. Alturas -/

/-- Zeros na faixa crítica com `|Im s| ≤ T` estão na linha. -/
def RHAte (T : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → |s.im| ≤ T → s.re = 1 / 2

theorem RHAte_mono {T T' : ℝ} (h : T ≤ T') (hT : RHAte T') : RHAte T :=
  fun s hz h0 h1 hT' => hT s hz h0 h1 (hT'.trans h)

/-- **RH ↔ RH até toda altura.** -/
theorem rh_iff_RHAte : RiemannHypothesis ↔ ∀ T : ℝ, RHAte T := by
  constructor
  · intro h T s hz h0 h1 _
    by_contra hre
    exact ATK.ZerosTruncados.naoRH_iff.not.mp (not_not.mpr h) ⟨s, hz, h0, h1, hre⟩
  · intro h
    by_contra hn
    obtain ⟨s, hz, h0, h1, hre⟩ := ATK.ZerosTruncados.naoRH_iff.mp hn
    exact hre (h |s.im| s hz h0 h1 le_rfl)

/-! ## 3. Larguras -/

/-- Todo zero não trivial tem `Re s < 1 − f(Im s)`. -/
def Largura (f : ℝ → ℝ) : Prop := ∀ s ∈ ATK.ZetaSimetria.Z, s.re < 1 - f s.im

/-- Subelo provado: a largura `c(t) = 1/(256·A t)`. -/
theorem largura_c : Largura fun t => 1 / (256 * ATK.ZetaRegiao.A t) :=
  fun s hs => (ATK.ZetaRegiao.faixa_estreitada s hs).2

theorem largura_mono {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t) (hg : Largura g) : Largura f :=
  fun s hs => (hg s hs).trans_le (by linarith [h s.im])

/-- **RH ↔ toda largura `f < 1/2`.** -/
theorem rh_iff_largura : RiemannHypothesis ↔ ∀ f : ℝ → ℝ, (∀ t, f t < 1 / 2) → Largura f := by
  constructor
  · intro h f hf s hs
    have hre : s.re = 1 / 2 := by
      by_contra hre
      exact ATK.ZerosTruncados.naoRH_iff.not.mp (not_not.mpr h) ⟨s, hs.1, hs.2.1, hs.2.2, hre⟩
    linarith [hf s.im]
  · intro h
    by_contra hn
    obtain ⟨s, hz, h0, h1, hre⟩ := ATK.ZerosTruncados.naoRH_iff.mp hn
    rcases lt_or_gt_of_ne hre with hl | hg
    · have hm : 1 - s ∈ ATK.ZetaSimetria.Z :=
        ⟨zero_espelho hz h0 h1, by simp; linarith, by simp; linarith⟩
      have := h (fun _ => s.re) (fun _ => hl) (1 - s) hm
      simp at this
    · have := h (fun _ => 1 - s.re) (fun _ => by linarith) s ⟨hz, h0, h1⟩
      simp at this

/-! ## 4. Rota suavizada (suficiente) -/

open scoped ArithmeticFunction.Moebius in
/-- Coeficientes suavizados `μ(k)(1 − ln k/ln N)`. -/
noncomputable def cS (N : ℕ) (k : Fin N) : ℝ :=
  (μ (k.val + 1) : ℝ) * (1 - Real.log (k.val + 1) / Real.log N)

/-- `‖r_N‖² ≤ C/ln N` a partir de `N = 2`. -/
def SuaveLog (C : ℝ) : Prop := ∀ N : ℕ, 2 ≤ N → residualSq N (cS N) ≤ C / Real.log N

/-- **A rota suavizada com decaimento `1/ln N` implica RH.** -/
theorem rh_de_suaveLog {C : ℝ} (h : SuaveLog C) : RiemannHypothesis := by
  refine ATK.NecessidadeRH.rh_iff_DN.mpr ?_
  have hlog : Tendsto (fun N : ℕ => C / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Eventually.of_forall DN_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (ATK.RiemannConcrete.DN_le_residualSq N (cS N)).trans (h N hN)

/-! ## 5. Limiares da distância de Nyman–Beurling -/

/-- Algum `D_N` fica abaixo de `ε`. -/
def E (ε : ℝ) : Prop := ∃ N : ℕ, DN N < ε

/-- Subelo provado para todo `ε > 1` (`D_0 ≤ 1`). -/
theorem E_maior_que_um {ε : ℝ} (hε : 1 < ε) : E ε :=
  ⟨0, (ATK.RiemannConcrete.DN_le_one 0).trans_lt hε⟩

theorem E_mono {a b : ℝ} (hab : a ≤ b) (ha : E a) : E b :=
  let ⟨N, hN⟩ := ha; ⟨N, hN.trans_le hab⟩

/-- `D_N → 0 ↔ ∀ ε > 0, ∃ N, D_N < ε` (monotonia e positividade de `D_N`). -/
theorem tendsto_iff_E : Tendsto DN atTop (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → E ε := by
  constructor
  · intro h ε hε
    exact (h.eventually (gt_mem_nhds hε)).exists
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (DN_nonneg n)]
    exact (ATK.RiemannConcrete.DN_antitone hn).trans_lt hN

/-- **RH ↔ todos os limiares `ε > 0` atingidos.** -/
theorem rh_iff_E : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → E ε :=
  ATK.NecessidadeRH.rh_iff_DN.trans tendsto_iff_E

end ATK.SubelosRH

#print axioms ATK.SubelosRH.Z_um
#print axioms ATK.SubelosRH.Z_de_rh
#print axioms ATK.SubelosRH.rh_iff_Z
#print axioms ATK.SubelosRH.rh_iff_RHAte
#print axioms ATK.SubelosRH.largura_c
#print axioms ATK.SubelosRH.rh_iff_largura
#print axioms ATK.SubelosRH.rh_de_suaveLog
#print axioms ATK.SubelosRH.E_maior_que_um
#print axioms ATK.SubelosRH.tendsto_iff_E
#print axioms ATK.SubelosRH.rh_iff_E
