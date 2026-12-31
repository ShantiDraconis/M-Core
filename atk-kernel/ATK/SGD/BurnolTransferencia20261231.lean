import ATK.GramSchur
import ATK.SGD.AttackTheorems

-- Serve a: rh (rota Burnol / Báez-Duarte). TRANSFERÊNCIA, não prova de RH. Sem baixa.

/-! # Burnol / T02 — lemas de transferência

Conhecido (não refeito): `GramSchur.rh_de_minorante_blocos`, `GramSchur.rh_of_block_energy`,
`GramSchur.rh_of_schur_unbounded` (#286/#289), `SGD.AttackTheorems.schur_gain_lower` (T02) e
`SGD.AttackTheorems.schur_complement_le` (λ_max(S) ≤ λ_max(C), sem RH) (#512).

Novo aqui (o que faltava): a composição explícita T02 + minorante por blocos.
* `rh_of_T02_block_lower` — TRANSFERÊNCIA: se em cada bloco o ganho de Schur domina `‖r_j‖²/Λ_j`
  (T02) e `‖r_j‖² ≥ a_j·Λ_j·D_{K_j}` com `Σ a_j = ∞`, então RH. A hipótese de cota inferior é pelo
  menos tão forte quanto RH; a recíproca (RH ⇒ essa cota) não está provada.
* `blockEnergy_single` — no bloco escalar (`K j = j+1`) a energia é exatamente `u²/s`: T02 é igualdade
  com `Λ = s`, e a transferência vira `rh_of_schur_unbounded`. -/

namespace ATK.SGD.BurnolTransferencia
open ATK.GramSchur Filter
open ATK.Conditional.Riemann (DN)

/-- Energia de Schur acumulada no bloco `[K j, K (j+1))`. -/
noncomputable def blockEnergy (K : ℕ → ℕ) (j : ℕ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 (K (j + 1)), uN k ^ 2 / sN k) -
    (∑ k ∈ Finset.Ico 1 (K j), uN k ^ 2 / sN k)

/-- TRANSFERÊNCIA (não prova): T02 por blocos + cota inferior relativa de `‖r‖²` ⇒ RH. -/
theorem rh_of_T02_block_lower (K : ℕ → ℕ) (hK : ∀ j, 1 ≤ K j) (rr Λ a : ℕ → ℝ)
    (hΛ : ∀ j, 0 < Λ j)
    (hT02 : ∀ j, rr j / Λ j ≤ blockEnergy K j)
    (hlow : ∀ j, a j * Λ j * DN (K j) ≤ rr j)
    (hdiv : Tendsto (fun J => ∑ j ∈ Finset.range J, a j) atTop atTop) :
    RiemannHypothesis := by
  refine rh_of_block_energy K a hK (fun j => ?_) hdiv
  have h1 : a j * DN (K j) = (a j * Λ j * DN (K j)) / Λ j := by
    field_simp [(hΛ j).ne']
  calc a j * DN (K j) = (a j * Λ j * DN (K j)) / Λ j := h1
    _ ≤ rr j / Λ j := div_le_div_of_nonneg_right (hlow j) (hΛ j).le
    _ ≤ blockEnergy K j := hT02 j

/-- Bloco escalar: a energia do bloco `j` é `u_{j+1}²/s_{j+1}`. -/
theorem blockEnergy_single (j : ℕ) :
    blockEnergy (fun j => j + 1) j = uN (j + 1) ^ 2 / sN (j + 1) := by
  unfold blockEnergy
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
  ring

/-- No bloco escalar T02 é exato (`Λ = s`, `‖r‖² = u²`), então a transferência só depende da cota
inferior `u_{j+1}² ≥ a_j·s_{j+1}·D_{j+1}`. -/
theorem rh_of_scalar_lower (a : ℕ → ℝ)
    (hlow : ∀ j, a j * sN (j + 1) * DN (j + 1) ≤ uN (j + 1) ^ 2)
    (hdiv : Tendsto (fun J => ∑ j ∈ Finset.range J, a j) atTop atTop) :
    RiemannHypothesis :=
  rh_of_T02_block_lower (fun j => j + 1) (fun j => by omega) (fun j => uN (j + 1) ^ 2)
    (fun j => sN (j + 1)) a (fun j => sN_pos (j + 1))
    (fun j => (blockEnergy_single j).symm ▸ le_refl _) hlow hdiv

#print axioms rh_of_T02_block_lower
#print axioms blockEnergy_single
#print axioms rh_of_scalar_lower
end ATK.SGD.BurnolTransferencia
