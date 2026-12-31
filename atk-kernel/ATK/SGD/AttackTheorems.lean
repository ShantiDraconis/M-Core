import Mathlib

-- Serve a: rh (rota Burnol / Gram–Schur) como lemas gerais; não serve a folha sozinho, sem baixa.
-- Origem: frente ChatGPT (SGD-T01..T04, 31/12 01:26), formalizado e compilado aqui.

/-! # SGD — teoremas gerais de ataque T01–T04

* T01 dissipação acumulada: `D_{n+1} = D_n(1 − C_n)`, `0 ≤ C_n ≤ 1` ⇒ `D_N ≤ D_0·exp(−Σ C_n)`;
  `Σ C_n = ∞` ⇒ `D_N → 0`. (O caso Gram–Schur concreto já está em `GramSchur.rh_de_minorante_blocos`.)
* T02 ganho de Schur sem inversa: `S` simétrico com `0 ≤ ⟪x,Sx⟫ ≤ Λ‖x‖²`, `r = S y`
  ⇒ `‖r‖² ≤ Λ·⟪y,r⟫`, isto é `Δ = r*S⁻¹r ≥ ‖r‖²/Λ`.
* T02' complemento de Schur dominado: `x(C − BᵀA⁻¹B)x ≤ xCx` para `A` definida positiva; logo
  `λ_max(S) ≤ λ_max(C)`, cota que não depende de RH.
* T03 cobertura de obstruções; T04 unicidade por monotonia forte. -/

namespace ATK.SGD.AttackTheorems
open Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ## T01 -/

theorem accumulated_dissipation (D C : ℕ → ℝ) (h0 : 0 ≤ D 0)
    (hC0 : ∀ n, 0 ≤ C n) (hC1 : ∀ n, C n ≤ 1) (hrec : ∀ n, D (n + 1) = D n * (1 - C n)) :
    ∀ N, D N ≤ D 0 * Real.exp (-∑ n ∈ range N, C n) := by
  have hD : ∀ n, 0 ≤ D n := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih => rw [hrec]; exact mul_nonneg ih (by linarith [hC1 n])
  intro N; induction N with
  | zero => simp
  | succ N ih =>
    rw [hrec, sum_range_succ, neg_add, Real.exp_add]
    have h1 : 1 - C N ≤ Real.exp (-C N) := by
      have := Real.add_one_le_exp (-C N); linarith
    calc D N * (1 - C N) ≤ D N * Real.exp (-C N) :=
          mul_le_mul_of_nonneg_left h1 (hD N)
      _ ≤ (D 0 * Real.exp (-∑ n ∈ range N, C n)) * Real.exp (-C N) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by ring

theorem dissipation_tendsto_zero (D C : ℕ → ℝ) (h0 : 0 ≤ D 0)
    (hC0 : ∀ n, 0 ≤ C n) (hC1 : ∀ n, C n ≤ 1) (hrec : ∀ n, D (n + 1) = D n * (1 - C n))
    (hdiv : Tendsto (fun N => ∑ n ∈ range N, C n) atTop atTop) :
    Tendsto D atTop (𝓝 0) := by
  have hD : ∀ n, 0 ≤ D n := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih => rw [hrec]; exact mul_nonneg ih (by linarith [hC1 n])
  have hup : Tendsto (fun N => D 0 * Real.exp (-∑ n ∈ range N, C n)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).const_mul (D 0)
    simpa [Function.comp] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hD
    (accumulated_dissipation D C h0 hC0 hC1 hrec)

/-! ## T02 -/

section T02
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz para uma forma simétrica semidefinida `⟪a, S b⟫`. -/
theorem psd_cauchy_schwarz (S : E →ₗ[ℝ] E) (hsym : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ)
    (hpsd : ∀ x, 0 ≤ ⟪x, S x⟫_ℝ) (a b : E) :
    ⟪a, S b⟫_ℝ ^ 2 ≤ ⟪a, S a⟫_ℝ * ⟪b, S b⟫_ℝ := by
  have hq : ∀ t : ℝ, 0 ≤ ⟪b, S b⟫_ℝ * (t * t) + (2 * ⟪a, S b⟫_ℝ) * t + ⟪a, S a⟫_ℝ := by
    intro t
    have h := hpsd (a + t • b)
    have hba : ⟪b, S a⟫_ℝ = ⟪a, S b⟫_ℝ := by rw [← hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hba] at h
    nlinarith [h]
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith [this]

/-- T02: com `r = S y` e `⟪x,Sx⟫ ≤ Λ‖x‖²`, vale `‖r‖² ≤ Λ ⟪y, r⟫`. -/
theorem schur_gain_lower (S : E →ₗ[ℝ] E) (hsym : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ)
    (hpsd : ∀ x, 0 ≤ ⟪x, S x⟫_ℝ) {Λ : ℝ} (hΛ : ∀ x, ⟪x, S x⟫_ℝ ≤ Λ * ‖x‖ ^ 2) (y : E) :
    ‖S y‖ ^ 2 ≤ Λ * ⟪y, S y⟫_ℝ := by
  set r := S y
  have h1 : ⟪y, S r⟫_ℝ = ‖r‖ ^ 2 := by
    rw [← hsym, real_inner_self_eq_norm_sq]
  have hcs := psd_cauchy_schwarz S hsym hpsd y r
  rw [h1] at hcs
  have hrr := hΛ r
  have hyy := hpsd y
  have hr2 : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hr2 with h0 | hpos
  · rw [← h0]
    by_cases hΛ0 : 0 ≤ Λ
    · exact mul_nonneg hΛ0 hyy
    · have hy' : ⟪y, S y⟫_ℝ ≤ 0 := le_trans (hΛ y) (mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt (not_le.mp hΛ0)) (sq_nonneg _))
      have : ⟪y, S y⟫_ℝ = 0 := le_antisymm hy' hyy
      rw [this, mul_zero]
  · have : (‖r‖ ^ 2) ^ 2 ≤ ⟪y, S y⟫_ℝ * (Λ * ‖r‖ ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hrr hyy)
    nlinarith [this]
end T02

/-! ## T02' complemento de Schur dominado -/

theorem schur_complement_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m m ℝ) (hA : A.PosDef) (x : m → ℝ) :
    x ⬝ᵥ ((C - Bᵀ * A⁻¹ * B) *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  have hinv : (A⁻¹).PosDef := hA.inv
  have h := hinv.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ x)
  have e : x ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  simp only [star_trivial] at h
  rw [Matrix.sub_mulVec, dotProduct_sub, e]
  linarith

/-! ## T03 e T04 -/

theorem cover_exclusion {α ι : Type*} (Ω : Set α) (cls : ι → Set α) (P : α → Prop)
    (hcov : Ω ⊆ ⋃ j, cls j) (hex : ∀ j, ∀ x ∈ cls j, P x → False) : ∀ x ∈ Ω, ¬ P x := by
  intro x hx hP
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
  exact hex j x hj hP

theorem strongly_monotone_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) {c : ℝ} (hc : 0 < c)
    (hmono : ∀ x y, c * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    {θ₁ θ₂ : E} (h1 : F θ₁ = 0) (h2 : F θ₂ = 0) : θ₁ = θ₂ := by
  have h := hmono θ₁ θ₂
  rw [h1, h2, sub_zero, inner_zero_left] at h
  have : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖θ₁ - θ₂‖ = 0 := by nlinarith [norm_nonneg (θ₁ - θ₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

#print axioms accumulated_dissipation
#print axioms dissipation_tendsto_zero
#print axioms psd_cauchy_schwarz
#print axioms schur_gain_lower
#print axioms schur_complement_le
#print axioms cover_exclusion
#print axioms strongly_monotone_unique
end ATK.SGD.AttackTheorems
