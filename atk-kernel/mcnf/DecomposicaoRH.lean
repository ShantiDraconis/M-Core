import ATK.NecessidadeRH

/-!
# MCNF.DecomposicaoRH — o produtor de RH reduzido a UM lema aberto, com molde Lean

Sem `sorry`, sem `axiom`. NÃO compilado (sem toolchain na sessão que o gerou): rode
`lake env lean mcnf/DecomposicaoRH.lean` dentro de `atk-kernel/` com a biblioteca `ATK` compilada.

Usa só o que já está no kernel auditado:
* `DN_le_residualSq`  : `D_N ≤ ‖χ − Σ c_k ρ_k‖²` para todo `c`      (transferência — PROVADA)
* `DN_antitone`       : `D_{N+1} ≤ D_N`                                  (monotonia — PROVADA)
* `DN_nonneg`                                                            (PROVADA)
* `ATK.NecessidadeRH.rh_iff_DN` : `RH ⇔ D_N → 0`, sem pontes            (Báez-Duarte — PROVADA)

O ÚNICO lema que não está provado é `LemaNucleoRH` (abaixo). Aqui ele é provado EQUIVALENTE a RH:
isto isola o núcleo, não o prova.
-/

open Filter Topology
open ATK.Conditional.Riemann ATK.RiemannConcrete

namespace MCNF.DecomposicaoRH

/-- Lema núcleo (ABERTO): para todo `ε > 0` existem `N` e coeficientes `c` com resíduo `< ε`. -/
def LemaNucleoRH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < ε

/-- O núcleo implica RH. -/
theorem nucleo_implica_rh (h : LemaNucleoRH) : RiemannHypothesis := by
  rw [ATK.NecessidadeRH.rh_iff_DN, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, c, hc⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ DN n := DN_nonneg n
  have h1 : DN n ≤ DN N := DN_antitone hn
  have h2 : DN N ≤ residualSq N c := DN_le_residualSq N c
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- RH implica o núcleo: portanto o núcleo NÃO é mais fácil que RH. -/
theorem rh_implica_nucleo (h : RiemannHypothesis) : LemaNucleoRH := by
  intro ε hε
  have ht := (ATK.NecessidadeRH.rh_iff_DN.1 h)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (DN_nonneg N)] at hN'
  have hlt : (⨅ c : Fin N → ℝ, residualSq N c) < ε := by
    have : DN N < ε := by linarith
    exact this
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨N, c, hc⟩

theorem rh_iff_nucleo : RiemannHypothesis ↔ LemaNucleoRH :=
  ⟨rh_implica_nucleo, nucleo_implica_rh⟩

end MCNF.DecomposicaoRH

#print axioms MCNF.DecomposicaoRH.rh_iff_nucleo
