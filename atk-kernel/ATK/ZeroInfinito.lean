import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.ZPow
import ATK.CertificadosZeta

/-!
# Zero e infinito preservados: L'Hôpital por ordens

Em vez de colapsar `0` e `∞` em valores, cada quantidade guarda sua **ordem** `m ∈ ℤ` e seu
**coeficiente líder** `u(z₀) ≠ 0`: `f(z) = (z − z₀)^m · u(z)` perto de `z₀`. Ordem `> 0` é um zero,
`< 0` é um infinito (polo), `0` é finito e não nulo.

* `Germe`, `Rep`: a representação.
* `rep_mul`: as ordens somam e os coeficientes multiplicam (`ord(f·g) = ord f + ord g`).
* `rep_inv`: a ordem troca de sinal (zero ↔ infinito).
* `lhopital_ordem`: se a soma das ordens é `0` (caso `0·∞`, ou `0/0` e `∞/∞` com ordens iguais),
  `f·g → u(z₀)·v(z₀)`: o limite é o produto dos coeficientes líderes.
* `lhopital_quociente`: `f/g → u(z₀)/v(z₀)` quando `ord f = ord g`.
* `germe_zeta_um`: `ζ` em `s = 1` tem ordem `−1` e coeficiente líder `1`.
* `ordem_zeta_finita`: em todo `ρ ≠ 1` a ordem de `ζ` é finita (ζ não se anula numa vizinhança).
* `residuo_log_deriv`: num zero `ρ` de ordem `n`, `(s − ρ)·ζ'(s)/ζ(s) → n` (o resíduo de `ζ'/ζ` é a
  ordem). Um zero fora da linha seria um ponto `ρ` com `Re ρ ≠ 1/2` e esse resíduo `≥ 1`.
-/

open Complex Filter Topology

namespace ATK.ZeroInfinito

/-- Germe em `z₀`: ordem inteira e coeficiente contínuo, não nulo em `z₀`. -/
structure Germe (z₀ : ℂ) where
  ord : ℤ
  u : ℂ → ℂ
  cont : ContinuousAt u z₀
  lider : u z₀ ≠ 0

/-- `f` é representado por `G` numa vizinhança furada de `z₀`. -/
def Rep {z₀ : ℂ} (G : Germe z₀) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] z₀, f z = (z - z₀) ^ G.ord * G.u z

def Germe.mul {z₀ : ℂ} (F G : Germe z₀) : Germe z₀ :=
  ⟨F.ord + G.ord, fun z => F.u z * G.u z, F.cont.mul G.cont, mul_ne_zero F.lider G.lider⟩

noncomputable def Germe.inv {z₀ : ℂ} (F : Germe z₀) : Germe z₀ :=
  ⟨-F.ord, fun z => (F.u z)⁻¹, F.cont.inv₀ F.lider, inv_ne_zero F.lider⟩

theorem sub_ne_zero_ev (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, z - z₀ ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr hz

/-- **As ordens somam.** -/
theorem rep_mul {z₀ : ℂ} {F G : Germe z₀} {f g : ℂ → ℂ} (hf : Rep F f) (hg : Rep G g) :
    Rep (F.mul G) (fun z => f z * g z) := by
  filter_upwards [hf, hg, sub_ne_zero_ev z₀] with z h1 h2 h3
  simp only [Germe.mul, h1, h2, zpow_add₀ h3]; ring

/-- **A ordem troca de sinal**: o inverso de um zero é um infinito, e vice-versa. -/
theorem rep_inv {z₀ : ℂ} {F : Germe z₀} {f : ℂ → ℂ} (hf : Rep F f) :
    Rep F.inv (fun z => (f z)⁻¹) := by
  filter_upwards [hf] with z h1
  simp only [Germe.inv, h1, mul_inv, zpow_neg]

/-- **L'Hôpital por ordens**: ordem total `0` ⇒ o limite é o produto dos coeficientes líderes. -/
theorem lhopital_ordem {z₀ : ℂ} {F G : Germe z₀} {f g : ℂ → ℂ} (hf : Rep F f) (hg : Rep G g)
    (h0 : F.ord + G.ord = 0) :
    Tendsto (fun z => f z * g z) (𝓝[≠] z₀) (𝓝 (F.u z₀ * G.u z₀)) := by
  have hc : Tendsto (fun z => F.u z * G.u z) (𝓝[≠] z₀) (𝓝 (F.u z₀ * G.u z₀)) :=
    ((F.cont.mul G.cont).tendsto).mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [rep_mul hf hg] with z hz
  rw [hz]; simp [Germe.mul, h0]

/-- **Ordem total positiva ⇒ o produto tende a zero.** -/
theorem lhopital_ordem_pos {z₀ : ℂ} {F G : Germe z₀} {f g : ℂ → ℂ} (hf : Rep F f)
    (hg : Rep G g) {k : ℕ} (hk : F.ord + G.ord = (k + 1 : ℕ)) :
    Tendsto (fun z => f z * g z) (𝓝[≠] z₀) (𝓝 0) := by
  have hc : Tendsto (fun z => (z - z₀) ^ (k + 1) * (F.u z * G.u z)) (𝓝[≠] z₀)
      (𝓝 ((z₀ - z₀) ^ (k + 1) * (F.u z₀ * G.u z₀))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (((continuous_id.sub continuous_const).pow _).continuousAt.mul
      (F.cont.mul G.cont)).tendsto
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul] at hc
  refine hc.congr' ?_
  filter_upwards [rep_mul hf hg] with z hz
  rw [hz]; simp only [Germe.mul, hk, zpow_natCast]

/-- **0/0 e ∞/∞ com a mesma ordem**: o quociente tende à razão dos coeficientes líderes. -/
theorem lhopital_quociente {z₀ : ℂ} {F G : Germe z₀} {f g : ℂ → ℂ} (hf : Rep F f)
    (hg : Rep G g) (h : F.ord = G.ord) :
    Tendsto (fun z => f z / g z) (𝓝[≠] z₀) (𝓝 (F.u z₀ / G.u z₀)) := by
  have := lhopital_ordem hf (rep_inv hg) (by simp [Germe.inv, h])
  simpa [Germe.inv, div_eq_mul_inv] using this

/-! ## ζ em `s = 1`: ordem `−1`, coeficiente `1` -/

/-- Coeficiente líder de `ζ` em `1`. -/
noncomputable def uZeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem uZeta_cont : ContinuousAt uZeta 1 := by
  rw [ContinuousAt, ← nhdsNE_sup_pure (1 : ℂ), tendsto_sup]
  refine ⟨?_, ?_⟩
  swap
  · rw [tendsto_pure_left]; intro t ht; exact mem_of_mem_nhds ht
  have h := riemannZeta_residue_one
  rw [show uZeta 1 = 1 by simp [uZeta]]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [uZeta, Function.update_of_ne hs]

noncomputable def germeZeta : Germe 1 :=
  ⟨-1, uZeta, uZeta_cont, by simp [uZeta]⟩

/-- **`ζ` em `1`**: `ζ(s) = (s − 1)^{−1} · u(s)` com `u(1) = 1`. -/
theorem germe_zeta_um : Rep germeZeta riemannZeta := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp [germeZeta, uZeta, Function.update_of_ne hs, zpow_neg]
  field_simp

/-- O fator `s − 1`: ordem `1`, coeficiente `1`. -/
def germeLinear : Germe 1 := ⟨1, fun _ => 1, continuousAt_const, one_ne_zero⟩

theorem rep_linear : Rep germeLinear (fun s => s - 1) := by
  filter_upwards with s; simp [germeLinear]

/-- `0 · ∞` em `s = 1`: ordens `1 + (−1) = 0`, limite `1 · 1 = 1`. -/
theorem zero_vezes_infinito_por_ordem :
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  have := lhopital_ordem rep_linear germe_zeta_um (by simp [germeLinear, germeZeta])
  simpa [germeLinear, germeZeta, uZeta] using this

/-! ## Zeros de ζ: ordem finita e resíduo de `ζ'/ζ` -/

/-- Em todo `ρ ≠ 1`, a ordem de anulamento de `ζ` é finita. -/
theorem ordem_zeta_finita {ρ : ℂ} (hρ : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU
    (show ρ ∈ ({1}ᶜ : Set ℂ) from hρ) htop
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) (this h2)

/-- **Resíduo da derivada logarítmica**: se `f = (z − ρ)^n · g` perto de `ρ`, com `g` analítica e
`g(ρ) ≠ 0`, então `(z − ρ) f'(z)/f(z) → n`. -/
theorem residuo_log_deriv_geral {f g : ℂ → ℂ} {ρ : ℂ} {n : ℕ} (hg : AnalyticAt ℂ g ρ)
    (hg0 : g ρ ≠ 0) (hfg : ∀ᶠ z in 𝓝 ρ, f z = (z - ρ) ^ n * g z) :
    Tendsto (fun z => (z - ρ) * deriv f z / f z) (𝓝[≠] ρ) (𝓝 (n : ℂ)) := by
  -- g' contínua em ρ
  have hgd : ContinuousAt (deriv g) ρ := hg.deriv.continuousAt
  have hlim : Tendsto (fun z => (n : ℂ) + (z - ρ) * deriv g z / g z) (𝓝[≠] ρ)
      (𝓝 ((n : ℂ) + (ρ - ρ) * deriv g ρ / g ρ)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuousAt_const.add (((continuous_id.sub continuous_const).continuousAt.mul hgd).div
      hg.continuousAt hg0)).tendsto
  simp only [sub_self, zero_mul, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  have hnear : ∀ᶠ z in 𝓝 ρ, f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := (show f =ᶠ[𝓝 ρ] fun w => (w - ρ) ^ n * g w from hfg).eventuallyEq_nhds
  have hga : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  filter_upwards [nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hga, nhdsWithin_le_nhds hgne,
    nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
  have hz : z - ρ ≠ 0 := sub_ne_zero.mpr h5
  have hd : HasDerivAt (fun w => (w - ρ) ^ n * g w)
      (((n : ℂ) * (z - ρ) ^ (n - 1) * 1) * g z + (z - ρ) ^ n * deriv g z) z :=
    (((hasDerivAt_id z).sub_const ρ).pow n).mul h2.differentiableAt.hasDerivAt
  rw [(hd.congr_of_eventuallyEq h1).deriv, h4]
  have hpow : (z - ρ) * (z - ρ) ^ (n - 1) * (n : ℂ) = (n : ℂ) * (z - ρ) ^ n := by
    cases n with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero n hz) h3)]
  have key : ((n : ℂ) + (z - ρ) * deriv g z / g z) * ((z - ρ) ^ n * g z) =
      (n : ℂ) * (z - ρ) ^ n * g z + (z - ρ) * (z - ρ) ^ n * deriv g z := by
    field_simp
  linear_combination key - (g z) * hpow

/-- **Num zero `ρ ≠ 1` de ζ, `(s − ρ) ζ'(s)/ζ(s) → ord_ρ ζ`.** -/
theorem residuo_log_deriv {ρ : ℂ} (hρ : ρ ≠ 1) :
    Tendsto (fun s => (s - ρ) * deriv riemannZeta s / riemannZeta s) (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt riemannZeta ρ : ℂ)) := by
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ
  obtain ⟨g, hg, hg0, hfg⟩ :=
    (ha.analyticOrderNatAt_eq_iff (ordem_zeta_finita hρ)).mp rfl
  exact residuo_log_deriv_geral hg hg0 (by simpa [smul_eq_mul] using hfg)

/-- Num zero, a ordem é `≥ 1`. -/
theorem ordem_pos_de_zero {ρ : ℂ} (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have ha : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ
  by_contra h
  push Not at h
  have h0 : analyticOrderNatAt riemannZeta ρ = 0 := by omega
  obtain ⟨g, _, hg0, hfg⟩ := (ha.analyticOrderNatAt_eq_iff (ordem_zeta_finita hρ)).mp h0
  have := hfg.self_of_nhds
  simp at this
  exact hg0 (this ▸ hz)

/-! ## Ordens no truncamento -/

/-- **Ordem do truncamento × ordem de ζ**: no zero certificado de `P₅₀` (item (C)), a ordem de `ζ`
é `0` e o coeficiente líder da cauda `T₅₀ = ζ − P₅₀` é `ζ(z) ≠ 0`. O zero do truncamento não
passa para `ζ`. -/
theorem ordem_C {c : ℂ} {r m : ℝ} (hm : 0 < m) (hre : 1 / 2 + r ≤ c.re)
    (h : ATK.CertificadosZeta.ZeroP50Certificado c r m) :
    ∃ z : ℂ, ATK.ZerosTruncados.P 50 z = 0 ∧ analyticOrderAt riemannZeta z = 0 ∧
      ATK.ZerosTruncados.T 50 z = riemannZeta z ∧ z.re ≠ 1 / 2 := by
  obtain ⟨z, hP, hT, _, hζ, hre'⟩ := ATK.CertificadosZeta.cauda_C hm hre h
  exact ⟨z, hP, analyticOrderAt_eq_zero.mpr (Or.inr hζ), hT, hre'⟩

end ATK.ZeroInfinito

#print axioms ATK.ZeroInfinito.rep_mul
#print axioms ATK.ZeroInfinito.lhopital_ordem
#print axioms ATK.ZeroInfinito.lhopital_ordem_pos
#print axioms ATK.ZeroInfinito.lhopital_quociente
#print axioms ATK.ZeroInfinito.germe_zeta_um
#print axioms ATK.ZeroInfinito.zero_vezes_infinito_por_ordem
#print axioms ATK.ZeroInfinito.ordem_zeta_finita
#print axioms ATK.ZeroInfinito.residuo_log_deriv
#print axioms ATK.ZeroInfinito.ordem_pos_de_zero
#print axioms ATK.ZeroInfinito.ordem_C
