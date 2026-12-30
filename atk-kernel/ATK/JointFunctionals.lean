import ATK.UnifiedObligations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# ATK — Funcionais não negativos conjuntos (RH, Beal) e soma ponderada (21/12/2026)

Proposta do titular. Incondicional (tudo provado aqui):

* `L = inf_N D_N ≥ 0`; `RH ⟺ L = 0 ⟺ ∀ ε > 0, ∃ N, D_N < ε`;
  `¬RH ⟺ L > 0 ⟺ ∃ ε > 0, ∀ N, D_N ≥ ε`;
* cota suficiente: `0 ≤ D_N ≤ K/log(N+2)` para todo `N` ⇒ `L = 0` ⇒ RH (com `N` explícito
  `⌈exp(K/ε)⌉` para cada `ε`);
* Beal: indicador `e_n` (1 se a caixa `n` tem contraexemplo), `E = Σ e_n/2^{n+1} ∈ [0,1]`,
  `Beal ⟺ E = 0`, `¬Beal ⟺ E > 0`;
* `F = L/(1+L) + E ≥ 0`, `F = 0 ⟺ RH ∧ Beal`;
* soma ponderada `𝓕 = Σ wᵢ Fᵢ` com `Fᵢ ≥ 0`, `wᵢ > 0`: `𝓕 = 0 ⟺ ∀ i, Fᵢ = 0`.

Condicional: a cota uniforme (O1) e `Fᵢ = 0`. Nada disso decide RH nem Beal.
-/

open Filter Topology ATK.Conditional.Riemann ATK.UnifiedObligations

namespace ATK.JointFunctionals

/-- `L = inf_N D_N`. -/
noncomputable def L : ℝ := ⨅ N, DN N

theorem L_nonneg : 0 ≤ L := Real.iInf_nonneg fun N => DN_nonneg N

theorem L_le (N : ℕ) : L ≤ DN N :=
  ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact DN_nonneg n⟩ N

/-- `L = 0 ⟺ ∀ ε > 0, ∃ N, D_N < ε`. -/
theorem L_zero_iff : L = 0 ↔ ∀ ε > 0, ∃ N, DN N < ε := by
  constructor
  · intro h ε hε
    have : L < ε := by rw [h]; exact hε
    obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt this
    exact ⟨N, hN⟩
  · intro h
    refine le_antisymm ?_ L_nonneg
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := h ε hε
    have := L_le N
    linarith

/-- **RH ⟺ ∀ ε > 0, ∃ N, D_N < ε.** -/
theorem rh_iff_eps : RiemannHypothesis ↔ ∀ ε > 0, ∃ N, DN N < ε :=
  rh_unificada.trans L_zero_iff

/-- **¬RH ⟺ ∃ ε > 0, ∀ N, D_N ≥ ε.** -/
theorem nao_rh_iff_eps : ¬ RiemannHypothesis ↔ ∃ ε > 0, ∀ N, ε ≤ DN N := by
  rw [rh_iff_eps]
  push_neg
  rfl

/-- `¬RH ⟺ L > 0`. -/
theorem nao_rh_iff_L_pos : ¬ RiemannHypothesis ↔ 0 < L := nao_rh_unificada

/-- **Cota suficiente com `N` explícito**: se `0 ≤ D_N ≤ K/log(N+2)`, então para todo `ε > 0` o
índice `N = ⌈exp(K/ε)⌉` tem `D_N < ε` (para `K > 0`). -/
theorem indice_explicito {K : ℝ} (hK : 0 < K) (h : ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2))
    {ε : ℝ} (hε : 0 < ε) : DN ⌈Real.exp (K / ε)⌉₊ < ε := by
  set N := ⌈Real.exp (K / ε)⌉₊
  have hexp : Real.exp (K / ε) ≤ N := Nat.le_ceil _
  have hlog : K / ε < Real.log ((N : ℝ) + 2) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    linarith
  have hlogpos : 0 < Real.log ((N : ℝ) + 2) := log_pos_N N
  calc DN N ≤ K / Real.log ((N : ℝ) + 2) := h N
    _ < ε := by
      rw [div_lt_iff₀ hlogpos]
      rw [div_lt_iff₀ hε] at hlog
      linarith

/-- A cota uniforme implica RH (via `L = 0`). -/
theorem rh_de_cota {K : ℝ} (hK : 0 < K) (h : ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2)) :
    RiemannHypothesis :=
  rh_iff_eps.mpr fun ε hε => ⟨_, indice_explicito hK h hε⟩

/-! ## Beal: indicador e série -/

open Classical in
/-- `e_n = 0` se a caixa `n` é válida, `1` se tem contraexemplo. -/
noncomputable def e (n : ℕ) : ℝ := if bealCaixa n then 0 else 1

theorem e_nonneg (n : ℕ) : 0 ≤ e n := by unfold e; split_ifs <;> norm_num

theorem e_le_one (n : ℕ) : e n ≤ 1 := by unfold e; split_ifs <;> norm_num

theorem e_eq_zero_iff (n : ℕ) : e n = 0 ↔ bealCaixa n := by
  unfold e; split_ifs with h <;> simp [h]

/-- Termo da série. -/
noncomputable def termoE (n : ℕ) : ℝ := e n / 2 ^ (n + 1)

theorem termoE_nonneg (n : ℕ) : 0 ≤ termoE n := by unfold termoE; have := e_nonneg n; positivity

theorem termoE_le (n : ℕ) : termoE n ≤ (1 / 2) * (1 / 2 : ℝ) ^ n := by
  unfold termoE
  have h1 := e_le_one n
  have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [div_le_iff₀ h2]
  have : (1 / 2) * (1 / 2 : ℝ) ^ n * 2 ^ (n + 1) = 1 := by
    rw [pow_succ, one_div, inv_pow]; field_simp
  linarith

theorem termoE_summable : Summable termoE :=
  Summable.of_nonneg_of_le termoE_nonneg termoE_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- `E = Σ e_n / 2^{n+1}`. -/
noncomputable def E : ℝ := ∑' n, termoE n

theorem E_nonneg : 0 ≤ E := tsum_nonneg termoE_nonneg

theorem E_le_one : E ≤ 1 := by
  have h := Summable.tsum_le_tsum termoE_le termoE_summable
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  unfold E
  linarith [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num]

/-- `E = 0 ⟺ toda caixa é válida`. -/
theorem E_eq_zero_iff : E = 0 ↔ ∀ n, bealCaixa n := by
  constructor
  · intro h n
    have hs : HasSum termoE 0 := by
      have := termoE_summable.hasSum; unfold E at h; rwa [h] at this
    have hz := (hasSum_zero_iff_of_nonneg termoE_nonneg).mp hs
    have hn : termoE n = 0 := by simpa using congrFun hz n
    unfold termoE at hn
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at hn
    rcases hn with hn | hn
    · exact (e_eq_zero_iff n).mp hn
    · exact absurd hn h2
  · intro h
    have : termoE = fun _ => 0 := funext fun n => by
      unfold termoE; rw [(e_eq_zero_iff n).mpr (h n)]; simp
    unfold E; rw [this, tsum_zero]

/-- **Beal ⟺ E = 0.** -/
theorem beal_iff_E : ATK.Conditional.Beal.BealConjectureQ ↔ E = 0 :=
  beal_iff_caixas.trans E_eq_zero_iff.symm

/-- **¬Beal ⟺ E > 0.** -/
theorem nao_beal_iff_E : ¬ ATK.Conditional.Beal.BealConjectureQ ↔ 0 < E := by
  rw [beal_iff_E]
  constructor
  · intro h; exact lt_of_le_of_ne E_nonneg (Ne.symm h)
  · intro h; exact ne_of_gt h

/-! ## Funcional conjunto e soma ponderada -/

/-- `F = L/(1+L) + E`. -/
noncomputable def F : ℝ := L / (1 + L) + E

theorem F_nonneg : 0 ≤ F := by
  unfold F; have := L_nonneg; have := E_nonneg; positivity

/-- **F = 0 ⟺ RH ∧ Beal.** -/
theorem F_eq_zero_iff : F = 0 ↔ RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjectureQ := by
  have hL := L_nonneg
  have hE := E_nonneg
  have h1 : 0 ≤ L / (1 + L) := by positivity
  rw [rh_unificada, beal_iff_E]
  unfold F
  constructor
  · intro h
    have hE0 : E = 0 := by linarith
    have hq : L / (1 + L) = 0 := by linarith
    rw [div_eq_zero_iff] at hq
    exact ⟨hq.resolve_right (by linarith), hE0⟩
  · rintro ⟨hL0, hE0⟩
    have hL0' : L = 0 := hL0
    rw [hL0', hE0]; simp

/-- Soma ponderada: `Σ wᵢ Fᵢ = 0 ⟺ ∀ i, Fᵢ = 0` (com `Fᵢ ≥ 0`, `wᵢ > 0`). -/
theorem soma_ponderada_zero_iff {m : ℕ} (w Fi : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hF : ∀ i, 0 ≤ Fi i) : ∑ i, w i * Fi i = 0 ↔ ∀ i, Fi i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le (hF i)]
  constructor
  · intro h i
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h | h
    · exact absurd h (hw i).ne'
    · exact h
  · intro h i _; rw [h i, mul_zero]


/-! ## Cotas da composição, cauda de Beal e contagem de grandes reduções -/

/-- Cada componente é controlado pela soma ponderada: `wᵢ Fᵢ ≤ 𝓕`. -/
theorem componente_le_soma {m : ℕ} (w Fi : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hF : ∀ i, 0 ≤ Fi i)
    (i : Fin m) : w i * Fi i ≤ ∑ j, w j * Fi j :=
  Finset.single_le_sum (f := fun j => w j * Fi j) (fun j _ => mul_nonneg (hw j).le (hF j))
    (Finset.mem_univ i)

/-- `𝓕 ≤ W · max Fᵢ` (com `W = Σ wᵢ`, para qualquer cota `M` de todos os `Fᵢ`). -/
theorem soma_le_W_max {m : ℕ} (w Fi : Fin m → ℝ) (hw : ∀ i, 0 < w i) {M : ℝ}
    (hM : ∀ i, Fi i ≤ M) : ∑ j, w j * Fi j ≤ (∑ j, w j) * M := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (hw j).le

/-- Soma parcial `E_M`. -/
noncomputable def EM (M : ℕ) : ℝ := ∑ n ∈ Finset.range M, termoE n

/-- `E_M ≤ E`. -/
theorem EM_le_E (M : ℕ) : EM M ≤ E :=
  termoE_summable.sum_le_tsum (Finset.range M) (fun n _ => termoE_nonneg n)

/-- Uma caixa com contraexemplo dá `E ≥ 2^{-(j+1)} > 0` (refutação quantitativa). -/
theorem E_ge_de_contraexemplo {j : ℕ} (h : ¬ bealCaixa j) : 1 / 2 ^ (j + 1) ≤ E := by
  have hj : termoE j = 1 / 2 ^ (j + 1) := by
    unfold termoE e; rw [if_neg h]
  rw [← hj]
  exact termoE_summable.le_tsum j (fun n _ => termoE_nonneg n)

/-! ## Dissipação de `D_N` -/

/-- `Δ_N = D_N − D_{N+1} ≥ 0`. -/
noncomputable def Δ (N : ℕ) : ℝ := DN N - DN (N + 1)

theorem Δ_nonneg (N : ℕ) : 0 ≤ Δ N := by
  unfold Δ; linarith [ATK.RiemannConcrete.DN_antitone (Nat.le_succ N)]

theorem soma_Δ (N : ℕ) : ∑ n ∈ Finset.range N, Δ n = DN 0 - DN N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; unfold Δ; ring

/-- **Telescópica**: `Σ Δ_n = D_0 − L`. -/
theorem hasSum_Δ : HasSum Δ (DN 0 - L) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg Δ_nonneg]
  simp_rw [soma_Δ]
  exact tendsto_const_nhds.sub ATK.RiemannConcrete.DN_tendsto_iInf

/-- **RH ⟺ Σ Δ_n = D_0** (esgotamento integral da energia residual). -/
theorem rh_iff_esgota : RiemannHypothesis ↔ ∑' n, Δ n = DN 0 := by
  rw [hasSum_Δ.tsum_eq, rh_unificada]
  show L = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- **Contagem de grandes reduções**: num conjunto finito `S` de índices com `Δ_n ≥ ε`,
`|S|·ε ≤ D_0 ≤ 1`. -/
theorem contagem_grandes {ε : ℝ} (S : Finset ℕ) (hS : ∀ n ∈ S, ε ≤ Δ n) :
    (S.card : ℝ) * ε ≤ 1 := by
  have h1 : (S.card : ℝ) * ε ≤ ∑ n ∈ S, Δ n := by
    have := Finset.card_nsmul_le_sum S Δ ε hS
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ n ∈ S, Δ n ≤ DN 0 - L :=
    hasSum_Δ.summable.sum_le_tsum S (fun n _ => Δ_nonneg n) |>.trans_eq hasSum_Δ.tsum_eq
  have h3 : DN 0 ≤ 1 := ATK.RiemannConcrete.DN_zero_le_one
  linarith [L_nonneg]

end ATK.JointFunctionals

#print axioms ATK.JointFunctionals.rh_iff_eps
#print axioms ATK.JointFunctionals.nao_rh_iff_eps
#print axioms ATK.JointFunctionals.indice_explicito
#print axioms ATK.JointFunctionals.rh_de_cota
#print axioms ATK.JointFunctionals.E_le_one
#print axioms ATK.JointFunctionals.beal_iff_E
#print axioms ATK.JointFunctionals.nao_beal_iff_E
#print axioms ATK.JointFunctionals.F_eq_zero_iff
#print axioms ATK.JointFunctionals.soma_ponderada_zero_iff
#print axioms ATK.JointFunctionals.componente_le_soma
#print axioms ATK.JointFunctionals.soma_le_W_max
#print axioms ATK.JointFunctionals.EM_le_E
#print axioms ATK.JointFunctionals.E_ge_de_contraexemplo
#print axioms ATK.JointFunctionals.hasSum_Δ
#print axioms ATK.JointFunctionals.rh_iff_esgota
#print axioms ATK.JointFunctionals.contagem_grandes
