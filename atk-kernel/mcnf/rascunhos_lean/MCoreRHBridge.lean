import Mathlib

/-!
# MCore.RH.R0 — ponte htransfer / hwitness (somente Mathlib)

Sem `sorry`, sem `axiom`. Os dois alvos abertos entram como HIPÓTESES explícitas
(`HTransfer`, `HWitness`, `BaezDuarte`), nunca como axiomas.

ATENÇÃO: este arquivo NÃO foi compilado (não há Lean/Mathlib no ambiente em que foi escrito).
Rode `lake build` e `#print axioms` antes de confiar em qualquer linha.

O que este arquivo NÃO faz: não prova `HTransfer` (o `D_N` concreto não está no M-Core público),
não prova `HWitness` e não prova RH. `HWitness` + `HTransfer` + critério de Báez-Duarte
já implicam RH, então `HWitness` incondicional é equivalente ao próprio problema.
-/

open Filter Topology

namespace MCore.RH.R0

/-! ## 1. Identidades aritméticas (as duas do texto) -/

lemma nat_mod_cast_eq_sub_mul_div (j k : ℕ) :
    ((j % k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) * ((j / k : ℕ) : ℝ) := by
  have h : j % k + k * (j / k) = j := Nat.mod_add_div j k
  have hcast : ((j % k : ℕ) : ℝ) + (k : ℝ) * ((j / k : ℕ) : ℝ) = (j : ℝ) := by
    exact_mod_cast h
  linarith

lemma tail_weight_telescoping {J M : ℕ} (hJM : J ≤ M) :
    ∑ j ∈ Finset.Icc (J + 1) M, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) =
      1 / ((J : ℝ) + 1) - 1 / ((M : ℝ) + 1) := by
  induction M, hJM using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (J + 1) J = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  | succ k hJk ih =>
    have hsplit : Finset.Icc (J + 1) (k + 1) = insert (k + 1) (Finset.Icc (J + 1) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (k + 1) ∉ Finset.Icc (J + 1) k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    push_cast
    field_simp
    ring

/-! ## 2. A forma quadrática Q_{N,M}(1, λ) -/

/-- Peso `1 / (j (j+1))`. -/
noncomputable def w (j : ℕ) : ℝ := 1 / ((j : ℝ) * ((j : ℝ) + 1))

lemma w_nonneg (j : ℕ) : 0 ≤ w j := by
  unfold w
  positivity

/-- `Q N M lam = ∑_{j=1}^M w j * (1 + ∑_{k=2}^N lam k * (j mod k))²`. -/
noncomputable def Q (N M : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M,
    w j * (1 + ∑ k ∈ Finset.Icc 2 N, lam k * ((j % k : ℕ) : ℝ)) ^ 2

lemma Q_nonneg (N M : ℕ) (lam : ℕ → ℝ) : 0 ≤ Q N M lam := by
  unfold Q
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (w_nonneg j) (sq_nonneg _))

/-- Caso finito N=2, M=4 com `lam 2 = -1`: valor `13/60` (dual de `60/13`). -/
lemma Q_two_four :
    Q 2 4 (fun k => if k = 2 then (-1 : ℝ) else 0) = 13 / 60 := by
  have h14 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have h22 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  unfold Q w
  rw [h14, h22]
  simp [Finset.sum_insert, Finset.sum_singleton]
  norm_num

/-! ## 3. A ponte condicional (única parte com conteúdo analítico provado aqui) -/

/-- Alvo (a): transferência de `D N` para `Q`. Hipótese, não axioma. -/
def HTransfer (D : ℕ → ℝ) (lam : ℕ → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → D N ≤ Q N (100 * N ^ 5) (lam N) + 1 / (N : ℝ)

/-- Alvo (b): cota uniforme com `log(N+2)`. Hipótese, não axioma. -/
def HWitness (lam : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    Real.log ((N : ℝ) + 2) * Q N (100 * N ^ 5) (lam N) ≤ C

/-- `HTransfer ∧ HWitness ∧ D ≥ 0  ⟹  D N → 0`. -/
theorem D_tendsto_zero (D : ℕ → ℝ) (lam : ℕ → ℕ → ℝ)
    (hD : ∀ N, 0 ≤ D N) (ht : HTransfer D lam) (hw : HWitness lam) :
    Tendsto D atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hw
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ => C / Real.log ((N : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h3 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hsum : Tendsto (fun N : ℕ => C / Real.log ((N : ℝ) + 2) + 1 / (N : ℝ))
      atTop (𝓝 0) := by
    simpa using h2.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall hD) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hpos : 0 < Real.log ((N : ℝ) + 2) := by
    apply Real.log_pos
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hQ : Q N (100 * N ^ 5) (lam N) ≤ C / Real.log ((N : ℝ) + 2) := by
    rw [le_div_iff₀ hpos]
    have := hC N hN
    linarith [mul_comm (Q N (100 * N ^ 5) (lam N)) (Real.log ((N : ℝ) + 2))]
  have := ht N hN
  linarith

/-- Critério de Báez-Duarte como HIPÓTESE (teorema externo, não formalizado aqui). -/
def BaezDuarte (D : ℕ → ℝ) : Prop :=
  Tendsto D atTop (𝓝 0) → RiemannHypothesis

/-- Consequência: `HTransfer ∧ HWitness` (+ Báez-Duarte) implicam RH.
Logo `HWitness` incondicional não é um passo intermediário: é equivalente a RH. -/
theorem rh_of_bridge (D : ℕ → ℝ) (lam : ℕ → ℕ → ℝ)
    (hD : ∀ N, 0 ≤ D N) (ht : HTransfer D lam) (hw : HWitness lam)
    (hBD : BaezDuarte D) : RiemannHypothesis :=
  hBD (D_tendsto_zero D lam hD ht hw)

end MCore.RH.R0

#print axioms MCore.RH.R0.rh_of_bridge
