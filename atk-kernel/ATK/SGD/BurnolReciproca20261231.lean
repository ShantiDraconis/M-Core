import ATK.SGD.BurnolTransferencia20261231

-- Serve a: rh (rota Burnol / Báez-Duarte). Equivalência provada, não prova de RH. Sem baixa.

/-! # Burnol / T02 — recíproca escalar

`#516` deu a transferência `rh_of_scalar_lower` (cota inferior escalar ⇒ RH). Aqui a recíproca:
RH ⇒ a cota inferior escalar vale com `a_j = u_{j+1}²/(s_{j+1}·D_{j+1})` (a perda relativa) e
`Σ a_j = ∞`. Junto: `rh_iff_scalar_lower`, isto é, a cota inferior escalar é EQUIVALENTE a RH.
No caso escalar T02 é exato: com `y = u/s`, `‖s·y‖² = s·⟪y, s·y⟫ = u²` e a energia do bloco é `⟪y, s·y⟫`.
Os blocos de Gram de dimensão > 1 ficam fora. -/

namespace ATK.SGD.BurnolReciproca
open ATK.GramSchur ATK.SGD.BurnolTransferencia Filter
open ATK.Conditional.Riemann (DN DN_nonneg)

/-- Perda relativa no passo `j+1 → j+2`. -/
noncomputable def aEsc (j : ℕ) : ℝ := uN (j + 1) ^ 2 / (sN (j + 1) * DN (j + 1))

theorem aEsc_nonneg (j : ℕ) : 0 ≤ aEsc j :=
  div_nonneg (sq_nonneg _) (mul_pos (sN_pos _) (ATK.RelacionalDN.DN_pos _)).le

/-- A cota inferior escalar vale com igualdade para `aEsc`. -/
theorem aEsc_low (j : ℕ) : aEsc j * sN (j + 1) * DN (j + 1) ≤ uN (j + 1) ^ 2 := by
  have hs := sN_pos (j + 1); have hD := ATK.RelacionalDN.DN_pos (j + 1)
  apply le_of_eq; unfold aEsc; field_simp

theorem DN_step (j : ℕ) : DN (j + 1 + 1) = (1 - aEsc j) * DN (j + 1) := by
  have hs := sN_pos (j + 1); have hD := ATK.RelacionalDN.DN_pos (j + 1)
  rw [DN_succ]; unfold aEsc; field_simp

theorem DN_antitone : Antitone DN :=
  antitone_nat_of_succ_le fun n => by
    rw [DN_succ]; linarith [div_nonneg (sq_nonneg (uN n)) (sN_pos n).le]

/-- `exp(−2t) ≤ 1 − t` para `0 ≤ t ≤ 1/2`. -/
theorem exp_neg_two_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hk : -2 * t ≤ 1 - (1 - t)⁻¹ := by
    rw [show 1 - (1 - t)⁻¹ = -t / (1 - t) by field_simp; ring]
    rw [le_div_iff₀ hpos]; nlinarith
  calc Real.exp (-2 * t) ≤ Real.exp (Real.log (1 - t)) := Real.exp_le_exp.2 (hk.trans hlog)
    _ = 1 - t := Real.exp_log hpos

/-- RECÍPROCA: RH ⇒ `Σ aEsc j = ∞`. -/
theorem rh_imp_scalar_div (h : RiemannHypothesis) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, aEsc j) atTop atTop := by
  by_contra hne
  have hmono : Monotone (fun J => ∑ j ∈ Finset.range J, aEsc j) := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hmn)
      (fun i _ _ => aEsc_nonneg i)
  obtain ⟨B, hB⟩ : ∃ B, ∀ J, ∑ j ∈ Finset.range J, aEsc j ≤ B := by
    by_contra hc
    push Not at hc
    exact hne (tendsto_atTop_atTop_of_monotone hmono fun b => (hc b).imp fun _ hJ => hJ.le)
  have hsum : Summable aEsc := summable_of_sum_range_le aEsc_nonneg hB
  obtain ⟨j0, hj0⟩ := (hsum.tendsto_atTop_zero.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hstep : ∀ j, j0 ≤ j → Real.exp (-2 * aEsc j) * DN (j + 1) ≤ DN (j + 1 + 1) := by
    intro j hj
    rw [DN_step j]
    exact mul_le_mul_of_nonneg_right (exp_neg_two_le _ (aEsc_nonneg j) (hj0 j hj)) (DN_nonneg _)
  have hfloor : ∀ m, DN (j0 + 1) * Real.exp (-2 * ∑ j ∈ Finset.Ico j0 (j0 + m), aEsc j)
      ≤ DN (j0 + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show j0 + (m + 1) = j0 + m + 1 by omega, Finset.sum_Ico_succ_top (by omega), mul_add,
        Real.exp_add]
      have hs := hstep (j0 + m) (by omega)
      calc DN (j0 + 1) * (Real.exp (-2 * ∑ j ∈ Finset.Ico j0 (j0 + m), aEsc j) *
            Real.exp (-2 * aEsc (j0 + m)))
          = Real.exp (-2 * aEsc (j0 + m)) *
            (DN (j0 + 1) * Real.exp (-2 * ∑ j ∈ Finset.Ico j0 (j0 + m), aEsc j)) := by ring
        _ ≤ Real.exp (-2 * aEsc (j0 + m)) * DN (j0 + 1 + m) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-2 * aEsc (j0 + m)) * DN (j0 + m + 1) := by rw [show j0 + 1 + m = j0 + m + 1 by omega]
        _ ≤ DN (j0 + m + 1 + 1) := hs
        _ = DN (j0 + 1 + (m + 1)) := by rw [show j0 + m + 1 + 1 = j0 + 1 + (m + 1) by omega]
  have hIco : ∀ m, ∑ j ∈ Finset.Ico j0 (j0 + m), aEsc j ≤ B := fun m =>
    (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
      (fun i _ _ => aEsc_nonneg i)).trans (hB (j0 + m))
  set L := DN (j0 + 1) * Real.exp (-2 * B) with hL
  have hLpos : 0 < L := mul_pos (ATK.RelacionalDN.DN_pos _) (Real.exp_pos _)
  have hLle : L ≤ DN (j0 + 1) := by
    have : Real.exp (-2 * B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [ATK.RelacionalDN.DN_pos (j0 + 1)]
  apply (DN_uniform_floor_iff_not_RH.1 ⟨L, hLpos, fun N => ?_⟩) h
  rcases le_or_gt N (j0 + 1) with hN | hN
  · exact hLle.trans (DN_antitone hN)
  · obtain ⟨m, rfl⟩ : ∃ m, N = j0 + 1 + m := ⟨N - (j0 + 1), by omega⟩
    refine le_trans ?_ (hfloor m)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hIco m]))
      (DN_nonneg _)

/-- EQUIVALÊNCIA (não prova de RH): RH ⇔ existe cota inferior escalar com soma divergente. -/
theorem rh_iff_scalar_lower : RiemannHypothesis ↔ ∃ a : ℕ → ℝ,
    (∀ j, a j * sN (j + 1) * DN (j + 1) ≤ uN (j + 1) ^ 2) ∧
    Tendsto (fun J => ∑ j ∈ Finset.range J, a j) atTop atTop :=
  ⟨fun h => ⟨aEsc, aEsc_low, rh_imp_scalar_div h⟩,
   fun ⟨a, h1, h2⟩ => rh_of_scalar_lower a h1 h2⟩

/-- T02 escalar exato: com `y = u/s`, `(s·y)² = s·(y·(s·y)) = u²`, e a energia do bloco escalar
é `y·(s·y)`. -/
theorem T02_scalar_exact (j : ℕ) :
    let y := uN (j + 1) / sN (j + 1)
    (sN (j + 1) * y) ^ 2 = sN (j + 1) * (y * (sN (j + 1) * y)) ∧
    (sN (j + 1) * y) ^ 2 = uN (j + 1) ^ 2 ∧
    blockEnergy (fun j => j + 1) j = y * (sN (j + 1) * y) := by
  have hs := (sN_pos (j + 1)).ne'
  refine ⟨by ring, by field_simp, ?_⟩
  rw [blockEnergy_single]; field_simp

#print axioms rh_imp_scalar_div
#print axioms rh_iff_scalar_lower
#print axioms T02_scalar_exact
end ATK.SGD.BurnolReciproca
