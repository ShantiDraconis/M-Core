import ATK.Oraculo.FolhasArquivos20261229
import ATK.RiemannConcrete
import ATK.NecessidadeRH
import Mathlib.Analysis.Real.Hyperreal

/-!
# Tipos de zero (29/12/2026)

Pedido do usuário: nenhum "0 sozinho"; convergência com resto, hiper-reais e o conjunto de todos os
tipos de zero. Cada zero passa a ter um tipo:

* `exato`: `x = 0` em `ℝ` (o `0` de `ℝ` é a classe de Cauchy da sequência nula, não um corte);
* `limite`: `ZeroComResto x r`: `|x N| ≤ r N` para todo `N` e `r N → 0`, com o resto `r` escrito;
* `infinitesimal`: `x : ℝ*` com `x.Tendsto (𝓝 0)` (parte padrão 0, finito);
* `numerico`: valor calculado fora do kernel; `VERIFICATION_REQUIRED`, nunca fecha nada.

Relações provadas: com resto ⇒ limite ⇒ infinitesimal (`ofSeq`); para um real padrão,
infinitesimal ⇔ exato; e as que falham: limite ⇏ exato termo a termo, infinitesimal ⇏ limite.

Para RH e Beal, as três versões (exata, com resto, hiper-real) são **equivalentes à folha**: a versão
nova não afrouxa a folha.
-/

open Filter Topology

namespace ATK.Oraculo.TiposZero

/-- Os tipos de zero. -/
inductive TipoZero
  | exato
  | limite
  | infinitesimal
  | numerico
  deriving DecidableEq, Repr

/-- Zero por convergência com resto explícito. -/
def ZeroComResto (x r : ℕ → ℝ) : Prop := (∀ N, |x N| ≤ r N) ∧ Tendsto r atTop (𝓝 0)

/-- Zero infinitesimal (hiper-real). -/
def ZeroInfinitesimal (x : ℝ*) : Prop := x.Tendsto (𝓝 0)

theorem comResto_tendsto {x r : ℕ → ℝ} (h : ZeroComResto x r) : Tendsto x atTop (𝓝 0) :=
  squeeze_zero_norm (fun N => by simpa [Real.norm_eq_abs] using h.1 N) h.2

theorem tendsto_iff_comResto (x : ℕ → ℝ) : Tendsto x atTop (𝓝 0) ↔ ∃ r, ZeroComResto x r := by
  refine ⟨fun h => ⟨fun N => |x N|, fun N => le_rfl, ?_⟩, fun ⟨r, hr⟩ => comResto_tendsto hr⟩
  simpa using h.abs

theorem infinitesimal_de_limite {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝 0)) :
    ZeroInfinitesimal (Hyperreal.ofSeq x) :=
  Hyperreal.tendsto_ofSeq.mpr (h.mono_left Nat.hyperfilter_le_atTop)

/-- Para um real padrão, infinitesimal ⇔ exato. -/
theorem infinitesimal_padrao_iff (c : ℝ) :
    ZeroInfinitesimal (Hyperreal.ofSeq fun _ => c) ↔ c = 0 := by
  unfold ZeroInfinitesimal
  rw [Hyperreal.tendsto_ofSeq]
  exact tendsto_const_nhds_iff

/-- Falha 1: limite não dá zero exato termo a termo. -/
theorem limite_nao_exato :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) ∧ ∀ N : ℕ, 1 / ((N : ℝ) + 1) ≠ 0 :=
  ⟨tendsto_one_div_add_atTop_nhds_zero_nat, fun N => by positivity⟩

/-- Falha 2: infinitesimal não dá limite (o hiperfiltro é mais fino que `atTop`). -/
theorem infinitesimal_nao_limite :
    ∃ x : ℕ → ℝ, ZeroInfinitesimal (Hyperreal.ofSeq x) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  classical
  by_cases hE : {n : ℕ | Even n} ∈ (hyperfilter ℕ : Filter ℕ)
  · refine ⟨fun n => if Even n then 0 else 1, ?_, ?_⟩
    · unfold ZeroInfinitesimal; rw [Hyperreal.tendsto_ofSeq]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hE] with n hn
      simp [show Even n from hn]
    · intro h
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
      have := hN (2 * N + 1) (by omega)
      simp [Nat.not_even_two_mul_add_one] at this
      norm_num at this
  · have hO : {n : ℕ | Even n}ᶜ ∈ (hyperfilter ℕ : Filter ℕ) :=
      (Ultrafilter.compl_mem_iff_notMem).mpr hE
    refine ⟨fun n => if Even n then 1 else 0, ?_, ?_⟩
    · unfold ZeroInfinitesimal; rw [Hyperreal.tendsto_ofSeq]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hO] with n hn
      simp [show ¬ Even n from hn]
    · intro h
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
      have := hN (2 * N) (by omega)
      simp [even_two_mul] at this
      norm_num at this

/-! ## Sequência indicadora de uma propriedade monótona -/

/-- `1` a partir do primeiro `N` em que `P N` vale, `0` antes. -/
noncomputable def ind (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical exact if P N then 1 else 0

variable {P : ℕ → Prop}

/-- Para `P` monótona, as três versões de "a indicadora é zero" coincidem com `∀ N, ¬ P N`. -/
theorem ind_tres_tipos (hP : ∀ n m, n ≤ m → P n → P m) :
    ((∀ N, ¬ P N) ↔ (∀ N, ind P N = 0)) ∧
    ((∀ N, ¬ P N) ↔ ZeroComResto (ind P) (ind P)) ∧
    ((∀ N, ¬ P N) ↔ ZeroInfinitesimal (Hyperreal.ofSeq (ind P))) := by
  classical
  have h0 : (∀ N, ¬ P N) → ∀ N, ind P N = 0 := fun h N => by simp [ind, h N]
  have hev : ∀ N, P N → ∀ᶠ n in atTop, ind P n = 1 := fun N hN => by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [ind, hP N n hn hN]
  refine ⟨⟨h0, fun h N hN => by simpa [ind, hN] using h N⟩, ⟨fun h => ?_, fun h N hN => ?_⟩,
    ⟨fun h => ?_, fun h N hN => ?_⟩⟩
  · have := h0 h
    refine ⟨fun N => by simp [this N], ?_⟩
    simpa [funext this] using (tendsto_const_nhds (x := (0 : ℝ)))
  · have h1 := comResto_tendsto h
    have h2 : Tendsto (ind P) atTop (𝓝 1) := tendsto_const_nhds.congr' (by
      filter_upwards [hev N hN] with n hn; exact hn.symm)
    exact one_ne_zero (tendsto_nhds_unique h2 h1)
  · have := h0 h
    unfold ZeroInfinitesimal; rw [Hyperreal.tendsto_ofSeq]
    simpa [funext this] using (tendsto_const_nhds (x := (0 : ℝ)))
  · unfold ZeroInfinitesimal at h; rw [Hyperreal.tendsto_ofSeq] at h
    have h2 : Tendsto (ind P) (hyperfilter ℕ : Filter ℕ) (𝓝 1) := tendsto_const_nhds.congr' (by
      filter_upwards [(hev N hN).filter_mono Nat.hyperfilter_le_atTop] with n hn; exact hn.symm)
    exact one_ne_zero (tendsto_nhds_unique h2 h)

/-! ## RH: três tipos de zero, todos equivalentes à folha -/

/-- Há zero fora da reta com `|Im| ≤ N`. -/
def PRH (N : ℕ) : Prop := ∃ ρ : ATK.ForaDaLinha.ZeroFora, |ρ.1.im| ≤ N

theorem PRH_mono : ∀ n m, n ≤ m → PRH n → PRH m := fun n m h ⟨ρ, hρ⟩ =>
  ⟨ρ, hρ.trans (by exact_mod_cast h)⟩

theorem rh_iff_nunca : ATK.Termos.RH.produtorQ ↔ ∀ N, ¬ PRH N := by
  rw [ATK.Termos.RH.produtor_iff_empty]
  constructor
  · rintro h N ⟨ρ, -⟩; exact h.false ρ
  · intro h; refine ⟨fun ρ => h ⌈|ρ.1.im|⌉₊ ⟨ρ, Nat.le_ceil _⟩⟩

/-- **RH em três tipos de zero**: exato, com resto e infinitesimal, todos ⇔ a folha. -/
theorem rh_tres_tipos :
    (ATK.Termos.RH.produtorQ ↔ ∀ N, ind PRH N = 0) ∧
    (ATK.Termos.RH.produtorQ ↔ ZeroComResto (ind PRH) (ind PRH)) ∧
    (ATK.Termos.RH.produtorQ ↔ ZeroInfinitesimal (Hyperreal.ofSeq (ind PRH))) := by
  obtain ⟨h1, h2, h3⟩ := ind_tres_tipos PRH_mono
  exact ⟨rh_iff_nunca.trans h1, rh_iff_nunca.trans h2, rh_iff_nunca.trans h3⟩

/-- **RH pelo defeito de Báez-Duarte com resto**: `RH ↔ ∃ r, D_N` com resto `r`. -/
theorem rh_iff_DN_comResto :
    RiemannHypothesis ↔ ∃ r, ZeroComResto ATK.Conditional.Riemann.DN r :=
  ATK.NecessidadeRH.rh_iff_DN.trans (tendsto_iff_comResto _)

/-- **RH em hiper-reais**: `RH ↔ D_N` é infinitesimal no hiperfiltro (usa `D_N` decrescente). -/
theorem rh_iff_DN_infinitesimal :
    RiemannHypothesis ↔ ZeroInfinitesimal (Hyperreal.ofSeq ATK.Conditional.Riemann.DN) := by
  rw [ATK.NecessidadeRH.rh_iff_DN]
  refine ⟨infinitesimal_de_limite, fun h => ?_⟩
  unfold ZeroInfinitesimal at h; rw [Hyperreal.tendsto_ofSeq] at h
  have hanti := ATK.RiemannConcrete.DN_antitone
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N =>
    ha.trans_le (ATK.Conditional.Riemann.DN_nonneg N), fun a ha => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, ATK.Conditional.Riemann.DN N < a := by
    by_contra hc; push_neg at hc
    have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a ≤ ATK.Conditional.Riemann.DN n :=
      Eventually.of_forall hc
    have := ge_of_tendsto h hev
    linarith
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hanti hn).trans_lt hN

/-! ## Beal: três tipos de zero, todos equivalentes à folha -/

/-- Há solução coprima residual com todos os parâmetros `≤ N`. -/
def PBeal (N : ℕ) : Prop :=
  ∃ a b c x y z : ℕ, a ≤ N ∧ b ≤ N ∧ c ≤ N ∧ x ≤ N ∧ y ≤ N ∧ z ≤ N ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
    ATK.BealCompleto.ResidualFinal x y z ∧ Nat.Coprime a b ∧ a ^ x + b ^ y = c ^ z

theorem PBeal_mono : ∀ n m, n ≤ m → PBeal n → PBeal m :=
  fun n m h ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, r⟩ =>
    ⟨a, b, c, x, y, z, ha.trans h, hb.trans h, hc.trans h, hx.trans h, hy.trans h, hz.trans h, r⟩

theorem beal_iff_nunca : ATK.BealCompleto.ExclusaoResidualFinal ↔ ∀ N, ¬ PBeal N := by
  constructor
  · rintro h N ⟨a, b, c, x, y, z, -, -, -, -, -, -, ha, hb, hc, hR, hab, he⟩
    exact h a b c x y z ha hb hc hR hab he
  · intro h a b c x y z ha hb hc hR hab he
    let N := max a (max b (max c (max x (max y z))))
    exact h N ⟨a, b, c, x, y, z, by omega, by omega, by omega, by omega, by omega, by omega,
      ha, hb, hc, hR, hab, he⟩

/-- **Beal em três tipos de zero**, todos ⇔ a parte aberta de Beal. -/
theorem beal_tres_tipos :
    (ATK.BealCompleto.ExclusaoResidualFinal ↔ ∀ N, ind PBeal N = 0) ∧
    (ATK.BealCompleto.ExclusaoResidualFinal ↔ ZeroComResto (ind PBeal) (ind PBeal)) ∧
    (ATK.BealCompleto.ExclusaoResidualFinal ↔ ZeroInfinitesimal (Hyperreal.ofSeq (ind PBeal))) := by
  obtain ⟨h1, h2, h3⟩ := ind_tres_tipos PBeal_mono
  exact ⟨beal_iff_nunca.trans h1, beal_iff_nunca.trans h2, beal_iff_nunca.trans h3⟩

end ATK.Oraculo.TiposZero
