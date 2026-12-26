import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Lemmas
import ATK.ZerosTruncados
import ATK.ZetaSimetria

/-!
# Zero e infinito com a mesma propriedade: a inversão da esfera de Riemann

* `inv : OnePoint ℂ → OnePoint ℂ` (`0 ↦ ∞`, `∞ ↦ 0`, `z ↦ 1/z`) é um **homeomorfismo involutivo**
  da esfera de Riemann (`homeoInv`). Na esfera, `0` e `∞` são pontos do mesmo tipo: um é a imagem
  do outro por uma simetria contínua.
* Coordenada de Cayley `w(s) = s/(1−s)`: leva `s = 0 ↦ 0`, o polo `s = 1 ↦ ∞`, e
  - a equação funcional `s ↦ 1 − s` vira a inversão `w ↦ 1/w` (`w_one_sub`), que troca `0` e `∞`;
  - a linha crítica `Re s = 1/2` vira o círculo unitário `‖w‖ = 1` (`norm_w_eq_one_iff`),
    o conjunto dos pontos que a inversão (composta com a conjugação) deixa fixos;
  - `Re s < 1/2` vira o disco `‖w‖ < 1` (`norm_w_lt_one_iff`).
* `rh_iff_circulo`: RH ⟺ todo zero na faixa tem `‖w‖ = 1`.
* `naoRH_iff_disco`: ¬RH ⟺ existe zero na faixa dentro do disco aberto `‖w‖ < 1`
  (o par simétrico pela equação funcional fica fora). Um zero fora da linha nunca vem sozinho.
-/

open Complex Filter Topology OnePoint

namespace ATK.EsferaInversao

/-! ## A inversão da esfera -/

/-- Inversão da esfera de Riemann. -/
noncomputable def inv (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) (fun z => if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ))

@[simp] theorem inv_infty : inv ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem inv_zero : inv ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  show (if (0 : ℂ) = 0 then ∞ else _) = ∞; simp
theorem inv_coe {z : ℂ} (hz : z ≠ 0) : inv (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  show (if z = 0 then ∞ else _) = _; simp [hz]

theorem inv_inv (x : OnePoint ℂ) : inv (inv x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [inv_coe hz, inv_coe (inv_ne_zero hz), _root_.inv_inv]

theorem inv_involutive : Function.Involutive inv := inv_inv

private theorem tendsto_coe_inv_cocompact :
    Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (coclosedCompact ℂ)
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact (continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded

private theorem tendsto_coe_inv_nhdsNE :
    Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
  have h := tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  exact h.comp tendsto_inv₀_nhdsNE_zero

theorem continuous_inv : Continuous inv := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · simp only [inv_infty]
    refine tendsto_coe_inv_cocompact.congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz
    rw [inv_coe hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      show Tendsto (fun x : ℂ => inv x) (𝓝 0) (𝓝 (inv ((0 : ℂ) : OnePoint ℂ)))
      rw [inv_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨tendsto_coe_inv_nhdsNE.congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [inv_coe hx]
      · rw [tendsto_pure_left]; intro s hs; simpa using mem_of_mem_nhds hs
    · have hev : (fun x : ℂ => inv x) =ᶠ[𝓝 z] fun x => ((x⁻¹ : ℂ) : OnePoint ℂ) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with x hx
        rw [inv_coe hx]
      refine ContinuousAt.congr ?_ hev.symm
      exact continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)

/-- **A inversão da esfera é um homeomorfismo**; ela troca `0` e `∞`. -/
noncomputable def homeoInv : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := inv
  invFun := inv
  left_inv := inv_inv
  right_inv := inv_inv
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

theorem troca_zero_infinito :
    homeoInv ((0 : ℂ) : OnePoint ℂ) = ∞ ∧ homeoInv ∞ = ((0 : ℂ) : OnePoint ℂ) :=
  ⟨inv_zero, inv_infty⟩

/-! ## A equação funcional como inversão -/

/-- Coordenada de Cayley. -/
noncomputable def w (s : ℂ) : ℂ := s / (1 - s)

theorem w_one_sub (s : ℂ) : w (1 - s) = (w s)⁻¹ := by
  simp only [w, sub_sub_cancel, inv_div]

theorem normSq_sub (s : ℂ) : normSq (1 - s) = normSq s + 1 - 2 * s.re := by
  simp [normSq_apply]; ring

theorem norm_w_eq_one_iff {s : ℂ} (hs1 : s ≠ 1) : ‖w s‖ = 1 ↔ s.re = 1 / 2 := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hp : 0 < ‖1 - s‖ := norm_pos_iff.mpr h1
  rw [w, norm_div, div_eq_one_iff_eq hp.ne']
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_sub]
  constructor <;> intro h <;> linarith

theorem norm_w_lt_one_iff {s : ℂ} (hs1 : s ≠ 1) : ‖w s‖ < 1 ↔ s.re < 1 / 2 := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hp : 0 < ‖1 - s‖ := norm_pos_iff.mpr h1
  rw [w, norm_div, div_lt_one hp]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_sub]
  constructor <;> intro h <;> linarith

/-- **RH ⟺ todo zero da faixa está no círculo fixo da inversão.** -/
theorem rh_iff_circulo :
    RiemannHypothesis ↔ ∀ ρ ∈ ATK.ZetaSimetria.Z, ‖w ρ‖ = 1 := by
  rw [← not_iff_not, ATK.ZerosTruncados.naoRH_iff]
  constructor
  · rintro ⟨ρ, hz, h0, h1, hre⟩ hall
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    exact hre ((norm_w_eq_one_iff hρ1).mp (hall ρ ⟨hz, h0, h1⟩))
  · intro h
    push Not at h
    obtain ⟨ρ, ⟨hz, h0, h1⟩, hn⟩ := h
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    exact ⟨ρ, hz, h0, h1, fun hre => hn ((norm_w_eq_one_iff hρ1).mpr hre)⟩

/-- **¬RH ⟺ há um zero da faixa dentro do disco `‖w‖ < 1`.** -/
theorem naoRH_iff_disco :
    ¬ RiemannHypothesis ↔ ∃ ρ ∈ ATK.ZetaSimetria.Z, ‖w ρ‖ < 1 := by
  rw [ATK.ZerosTruncados.naoRH_iff]
  constructor
  · rintro ⟨ρ, hz, h0, h1, hre⟩
    have hmem : ρ ∈ ATK.ZetaSimetria.Z := ⟨hz, h0, h1⟩
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
      exact ⟨ρ, hmem, (norm_w_lt_one_iff hρ1).mpr hlt⟩
    · have hm := ATK.ZetaSimetria.tensao_mem_Z hmem
      have h1' := hm.2.2
      have hne : ATK.ZetaSimetria.tensao ρ ≠ 1 := by
        intro h; rw [h] at h1'; simp at h1'
      refine ⟨_, hm, (norm_w_lt_one_iff hne).mpr ?_⟩
      rw [ATK.ZetaSimetria.re_tensao]; linarith
  · rintro ⟨ρ, ⟨hz, h0, h1⟩, hn⟩
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    have := (norm_w_lt_one_iff hρ1).mp hn
    exact ⟨ρ, hz, h0, h1, by linarith⟩

end ATK.EsferaInversao

#print axioms ATK.EsferaInversao.homeoInv
#print axioms ATK.EsferaInversao.troca_zero_infinito
#print axioms ATK.EsferaInversao.w_one_sub
#print axioms ATK.EsferaInversao.norm_w_eq_one_iff
#print axioms ATK.EsferaInversao.rh_iff_circulo
#print axioms ATK.EsferaInversao.naoRH_iff_disco
