import Mathlib

/-!
# ATK — dualidade infinitesimal-divergente: famílias `α t^p`, operadores `𝒩`, `C`, `D`

Formalização das construções do usuário de 30/12 (famílias duais, operador `𝒩 = AB/(A²+B²)`, ordens
`ν`, normalização `C = A·B̄/(|A|²+|B|²)`, dominância `D = (|A|²−|B|²)/(|A|²+|B|²)`).

* §1 Famílias `fam α p t = α·t^p` (`t > 0`, `α ∈ ℂ`, `p ∈ ℝ`): produto, quociente, inverso e potência
  exatos; razão e produto das duas orientações duais; comportamento do produto conforme `p ≷ q`;
  `Re`/`Im` da razão em forma polar.
* §2 `𝒩(A,B) = AB/(A²+B²)`: simetria, `𝒩 = 1/(A/B + B/A)`, `𝒩` só depende de `A/B` (com contraexemplo
  explícito: `(2, 1/4)` e `(4, 1/2)` dão o mesmo `𝒩`), `𝒩 → 0` com ordem exata `t^{p+q}` nas duas
  orientações.
* §3 Ordens `ν` via `Asymptotics.IsEquivalent` em `𝓝[>] 0`: leis de produto, quociente, inverso, potência;
  unicidade de `(α, p)` (logo `ν` bem definido); inversão `p ↔ −p`.
* §4 `C`, `D`: `C(B,A) = conj C(A,B)`, `|C| ≤ 1/2` com igualdade sse `|A| = |B|`, `4|C|² + D² = 1`,
  `(2 Re C, 2 Im C, D) ∈ S²`, invariância por `(A,B) ↦ (λA, λB)` (aplicação de Hopf `ℂ²∖0 → S²`),
  reconstrução `A/B = 2C/(1 − D)`.
* §5 Dominância: `D → −1` se `A` é infinitesimal relativo a `B`, `D → 1` no caso dual, `D` constante se
  as ordens coincidem; as duas orientações duais têm o mesmo `𝒩 → 0` e dominâncias opostas.

Só axiomas padrão. Não reduz nenhuma das sete folhas: são identidades sobre escalas, não sobre os
enunciados originais.
-/

open Filter Topology Asymptotics Complex

namespace ATK.DualidadeOrientada

/-! ## 1. Famílias `α t^p` -/

/-- `α · t^p`. -/
noncomputable def fam (α : ℂ) (p : ℝ) (t : ℝ) : ℂ := α * ((t ^ p : ℝ) : ℂ)

theorem fam_mul {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α p t * fam β q t = fam (α * β) (p + q) t := by
  unfold fam; rw [Real.rpow_add ht]; push_cast; ring

theorem fam_div {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α p t / fam β q t = fam (α / β) (p - q) t := by
  unfold fam; rw [Real.rpow_sub ht, mul_div_mul_comm]; push_cast; rfl

theorem fam_inv {t : ℝ} (ht : 0 < t) (α : ℂ) (p : ℝ) :
    (fam α p t)⁻¹ = fam α⁻¹ (-p) t := by
  unfold fam; rw [Real.rpow_neg ht.le, mul_inv]; push_cast; rfl

theorem fam_pow {t : ℝ} (ht : 0 < t) (α : ℂ) (p : ℝ) (n : ℕ) :
    (fam α p t) ^ n = fam (α ^ n) (p * n) t := by
  unfold fam; rw [Real.rpow_mul_natCast ht.le, mul_pow]; push_cast; rfl

theorem fam_zero (α : ℂ) (t : ℝ) : fam α 0 t = α := by simp [fam]

/-- Orientação 1 (`A` infinitesimal, `B` divergente): `A/B = (α/β) t^{p+q}`. -/
theorem ratio_dual₁ {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α p t / fam β (-q) t = fam (α / β) (p + q) t := by
  rw [fam_div ht, sub_neg_eq_add]

/-- Orientação 1: `AB = αβ t^{p−q}`. -/
theorem prod_dual₁ {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α p t * fam β (-q) t = fam (α * β) (p - q) t := by
  rw [fam_mul ht, ← sub_eq_add_neg]

/-- Orientação 2 (`A` divergente, `B` infinitesimal): `A/B = (α/β) t^{−(p+q)}`. -/
theorem ratio_dual₂ {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α (-p) t / fam β q t = fam (α / β) (-(p + q)) t := by
  rw [fam_div ht]; congr 1; ring

/-- Orientação 2: `AB = αβ t^{q−p}`. -/
theorem prod_dual₂ {t : ℝ} (ht : 0 < t) (α β : ℂ) (p q : ℝ) :
    fam α (-p) t * fam β q t = fam (α * β) (q - p) t := by
  rw [fam_mul ht]; congr 1; ring

/-! ### Comportamento de `c · t^e` quando `t → 0⁺` -/

theorem tendsto_rpow_pos {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ => t ^ e) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [Real.zero_rpow he.ne'] using h

theorem tendsto_rpow_pos_within {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ => t ^ e) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_pos he)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact Real.rpow_pos_of_pos ht e)

theorem tendsto_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun t : ℝ => t ^ e) (𝓝[>] 0) atTop := by
  have h := tendsto_inv_nhdsGT_zero.comp (tendsto_rpow_pos_within (e := -e) (by linarith))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, Real.rpow_neg (le_of_lt ht), inv_inv]

/-- `e > 0`: `c t^e → 0` (infinitesimal). -/
theorem fam_tendsto_zero (c : ℂ) {e : ℝ} (he : 0 < e) :
    Tendsto (fam c e) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_const_nhds (x := c)).mul
    ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_pos he))
  simp only [Function.comp, Complex.ofReal_zero, mul_zero] at h
  exact h

/-- `e = 0`: `c t^0 = c` (limite finito `c`). -/
theorem fam_tendsto_const (c : ℂ) : Tendsto (fam c 0) (𝓝[>] 0) (𝓝 c) := by
  have : fam c 0 = fun _ => c := funext fun t => fam_zero c t
  rw [this]; exact tendsto_const_nhds

/-- `e < 0`, `c ≠ 0`: `|c t^e| → ∞` (divergente). -/
theorem fam_norm_tendsto_atTop {c : ℂ} (hc : c ≠ 0) {e : ℝ} (he : e < 0) :
    Tendsto (fun t => ‖fam c e t‖) (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_neg he).const_mul_atTop (norm_pos_iff.mpr hc)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [fam, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht e)]

/-- O produto das duas componentes duais: infinitesimal (`p > q`), finito `αβ` (`p = q`) ou divergente
(`p < q`, `αβ ≠ 0`), na orientação 1. -/
theorem prod_dual₁_classes (α β : ℂ) (p q : ℝ) :
    (q < p → Tendsto (fun t => fam α p t * fam β (-q) t) (𝓝[>] 0) (𝓝 0)) ∧
    (p = q → Tendsto (fun t => fam α p t * fam β (-q) t) (𝓝[>] 0) (𝓝 (α * β))) ∧
    (p < q → α * β ≠ 0 → Tendsto (fun t => ‖fam α p t * fam β (-q) t‖) (𝓝[>] 0) atTop) := by
  have ev : (fun t => fam α p t * fam β (-q) t) =ᶠ[𝓝[>] 0] fam (α * β) (p - q) := by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact prod_dual₁ ht α β p q
  refine ⟨fun h => (fam_tendsto_zero _ (by linarith)).congr' ev.symm, fun h => ?_, fun h hc => ?_⟩
  · subst h; rw [sub_self] at ev; exact (fam_tendsto_const _).congr' ev.symm
  · have h2 := fam_norm_tendsto_atTop hc (e := p - q) (by linarith)
    exact h2.congr' (ev.mono fun t ht => by simp only [ht])

/-- Partes real e imaginária da razão em forma polar: `α = r_A e^{iθ_A}`, `β = r_B e^{iθ_B}`. -/
theorem ratio_re_im (rA rB θA θB s : ℝ) (hB : rB ≠ 0) :
    ((rA * exp (θA * I)) / (rB * exp (θB * I)) * (s : ℂ)).re = rA / rB * s * Real.cos (θA - θB) ∧
    ((rA * exp (θA * I)) / (rB * exp (θB * I)) * (s : ℂ)).im = rA / rB * s * Real.sin (θA - θB) := by
  have e : (rA * exp (θA * I)) / (rB * exp (θB * I)) * (s : ℂ) =
      ((rA / rB * s : ℝ) : ℂ) * exp (((θA - θB : ℝ) : ℂ) * I) := by
    have hB' : (rB : ℂ) ≠ 0 := by exact_mod_cast hB
    rw [show ((θA - θB : ℝ) : ℂ) * I = θA * I - θB * I by push_cast; ring, Complex.exp_sub]
    push_cast
    field_simp
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩


/-! ## 2. `𝒩(A,B) = AB/(A²+B²)` -/

/-- O operador simétrico `𝒩`. -/
noncomputable def N (A B : ℂ) : ℂ := A * B / (A ^ 2 + B ^ 2)

theorem N_symm (A B : ℂ) : N A B = N B A := by unfold N; rw [mul_comm, add_comm]

theorem N_eq_inv_sum {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    N A B = 1 / (A / B + B / A) := by
  unfold N
  rw [div_add_div _ _ hB hA, one_div_div]
  congr 1 <;> ring

/-- `𝒩` só depende da razão `z = A/B`: `𝒩 = z/(z²+1)`. -/
theorem N_eq_ratio (A : ℂ) {B : ℂ} (hB : B ≠ 0) : N A B = (A / B) / ((A / B) ^ 2 + 1) := by
  unfold N
  have h : (A / B) ^ 2 + 1 = (A ^ 2 + B ^ 2) / B ^ 2 := by field_simp
  rw [h, div_div_eq_mul_div]
  congr 1
  field_simp

theorem N_of_ratio_eq {A B A' B' : ℂ} (hB : B ≠ 0) (hB' : B' ≠ 0) (h : A / B = A' / B') :
    N A B = N A' B' := by
  rw [N_eq_ratio A hB, N_eq_ratio A' hB', h]

/-- **`𝒩` perde `A` e `B` em separado**: `(2, 1/4)` e `(4, 1/2)` têm a mesma razão `8` e o mesmo `𝒩`. -/
theorem N_perde_escalas :
    N 2 (1 / 4) = N 4 (1 / 2) ∧ (2 : ℂ) ≠ 4 ∧ (1 / 4 : ℂ) ≠ 1 / 2 := by
  refine ⟨N_of_ratio_eq (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

/-- Núcleo: `h(c s) = c s/((c s)² + 1)` com `s → 0`. -/
theorem tendsto_h_order {ι : Type*} {l : Filter ι} (c : ℂ) {s : ι → ℂ} (hs : Tendsto s l (𝓝 0))
    (hs0 : ∀ᶠ i in l, s i ≠ 0) :
    Tendsto (fun i => (c * s i) / ((c * s i) ^ 2 + 1) / s i) l (𝓝 c) := by
  have hden : Tendsto (fun i => (c * s i) ^ 2 + 1) l (𝓝 1) := by
    have := ((tendsto_const_nhds (x := c)).mul hs).pow 2 |>.add_const 1
    simpa using this
  have h := (tendsto_const_nhds (x := c)).div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hs0] with i hi
  simp only [Pi.div_apply]
  field_simp

theorem tendsto_h_zero {ι : Type*} {l : Filter ι} (c : ℂ) {s : ι → ℂ} (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => (c * s i) / ((c * s i) ^ 2 + 1)) l (𝓝 0) := by
  have hden : Tendsto (fun i => (c * s i) ^ 2 + 1) l (𝓝 1) := by
    have := ((tendsto_const_nhds (x := c)).mul hs).pow 2 |>.add_const 1
    simpa using this
  have h := ((tendsto_const_nhds (x := c)).mul hs).div hden one_ne_zero
  simp only [mul_zero, zero_div] at h
  exact h

theorem tendsto_ofReal_rpow {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ => ((t ^ e : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_pos he)
  rw [Complex.ofReal_zero] at this
  exact this

/-- Orientação 1 (`A = αt^p`, `B = βt^{−q}`, `p+q > 0`, `β ≠ 0`):
`𝒩 = αβ t^{p+q}/(α² t^{2(p+q)} + β²)`. -/
theorem N_dual₁_formula {t : ℝ} (ht : 0 < t) (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (p q : ℝ) :
    N (fam α p t) (fam β (-q) t) =
      α * β * ((t ^ (p + q) : ℝ) : ℂ) / (α ^ 2 * ((t ^ (p + q) : ℝ) : ℂ) ^ 2 + β ^ 2) := by
  have hB : fam β (-q) t ≠ 0 := by
    unfold fam; exact mul_ne_zero hβ (by exact_mod_cast (Real.rpow_pos_of_pos ht _).ne')
  rw [N_eq_ratio _ hB, ratio_dual₁ ht]
  unfold fam
  field_simp

/-- **Orientação 1: `𝒩 → 0` com ordem exata `t^{p+q}`**: `𝒩/t^{p+q} → α/β`. -/
theorem N_dual₁_order (α : ℂ) {β : ℂ} (hβ : β ≠ 0) {p q : ℝ} (hpq : 0 < p + q) :
    Tendsto (fun t => N (fam α p t) (fam β (-q) t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => N (fam α p t) (fam β (-q) t) / ((t ^ (p + q) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (α / β)) := by
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), N (fam α p t) (fam β (-q) t) =
      (α / β * ((t ^ (p + q) : ℝ) : ℂ)) / ((α / β * ((t ^ (p + q) : ℝ) : ℂ)) ^ 2 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hB : fam β (-q) t ≠ 0 := by
      unfold fam; exact mul_ne_zero hβ (by exact_mod_cast (Real.rpow_pos_of_pos ht _).ne')
    rw [N_eq_ratio _ hB, ratio_dual₁ ht]; rfl
  have hs0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((t ^ (p + q) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact_mod_cast (Real.rpow_pos_of_pos ht _).ne'
  refine ⟨(tendsto_h_zero (α / β) (tendsto_ofReal_rpow hpq)).congr' (ev.mono fun t h => h.symm),
    (tendsto_h_order (α / β) (tendsto_ofReal_rpow hpq) hs0).congr' (ev.mono fun t h => ?_)⟩
  simp only [h]

/-- **Orientação 2** (`A = αt^{−p}`, `B = βt^q`, `α ≠ 0`): `𝒩 → 0` com ordem `t^{p+q}` e
coeficiente `β/α`. -/
theorem N_dual₂_order {α : ℂ} (hα : α ≠ 0) (β : ℂ) {p q : ℝ} (hpq : 0 < p + q) :
    Tendsto (fun t => N (fam α (-p) t) (fam β q t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => N (fam α (-p) t) (fam β q t) / ((t ^ (p + q) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (β / α)) := by
  have h := N_dual₁_order β hα (p := q) (q := p) (by linarith)
  simp only [N_symm (fam α (-p) _), add_comm p q]
  exact h


/-! ## 3. Ordens `ν` via equivalência assintótica em `𝓝[>] 0` -/

/-- `f` tem ordem `p` e coeficiente `α`: `f ~ α t^p` quando `t → 0⁺`. -/
def TemOrdem (f : ℝ → ℂ) (α : ℂ) (p : ℝ) : Prop := f ~[𝓝[>] 0] fam α p

theorem nu_mul {f g : ℝ → ℂ} {α β : ℂ} {p q : ℝ} (hf : TemOrdem f α p) (hg : TemOrdem g β q) :
    TemOrdem (f * g) (α * β) (p + q) :=
  (IsEquivalent.mul hf hg).congr_right (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact fam_mul ht α β p q)

theorem nu_div {f g : ℝ → ℂ} {α β : ℂ} {p q : ℝ} (hf : TemOrdem f α p) (hg : TemOrdem g β q) :
    TemOrdem (f / g) (α / β) (p - q) :=
  (IsEquivalent.div hf hg).congr_right (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact fam_div ht α β p q)

/-- **Inversão dual `p ↔ −p`.** -/
theorem nu_inv {f : ℝ → ℂ} {α : ℂ} {p : ℝ} (hf : TemOrdem f α p) :
    TemOrdem f⁻¹ α⁻¹ (-p) :=
  (IsEquivalent.inv hf).congr_right (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact fam_inv ht α p)

theorem nu_pow {f : ℝ → ℂ} {α : ℂ} {p : ℝ} (hf : TemOrdem f α p) (n : ℕ) :
    TemOrdem (f ^ n) (α ^ n) (p * n) :=
  (IsEquivalent.pow hf n).congr_right (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact fam_pow ht α p n)

theorem fam_temOrdem (α : ℂ) (p : ℝ) : TemOrdem (fam α p) α p := IsEquivalent.refl

/-- **`ν` bem definido**: se `α t^p ~ β t^q` com `α, β ≠ 0`, então `p = q` e `α = β`. -/
theorem nu_unique {α β : ℂ} {p q : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : fam α p ~[𝓝[>] 0] fam β q) : p = q ∧ α = β := by
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), fam β q t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold fam; exact mul_ne_zero hβ (by exact_mod_cast (Real.rpow_pos_of_pos ht _).ne')
  have h1 := (isEquivalent_iff_tendsto_one hne).mp h
  have ev : fam α p / fam β q =ᶠ[𝓝[>] 0] fam (α / β) (p - q) := by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact fam_div ht α β p q
  have h2 := h1.congr' ev
  have hαβ : α / β ≠ 0 := div_ne_zero hα hβ
  rcases lt_trichotomy (p - q) 0 with hlt | heq | hgt
  · exfalso
    have hn := fam_norm_tendsto_atTop hαβ hlt
    have hb := (continuous_norm.tendsto _).comp h2
    exact not_tendsto_nhds_of_tendsto_atTop hn _ hb
  · have hpq : p = q := by linarith
    refine ⟨hpq, ?_⟩
    rw [heq] at h2
    have h3 := tendsto_nhds_unique h2 (fam_tendsto_const (α / β))
    rw [eq_comm, div_eq_one_iff_eq hβ] at h3
    exact h3
  · exfalso
    have h3 := tendsto_nhds_unique h2 (fam_tendsto_zero (α / β) hgt)
    exact one_ne_zero h3

/-! ## 4. Normalização `C` e dominância `D` -/

/-- `|A|² + |B|²`. -/
noncomputable def S (A B : ℂ) : ℝ := normSq A + normSq B

theorem S_pos {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) : 0 < S A B := by
  unfold S
  rcases h with h | h
  · have := normSq_pos.mpr h; have := normSq_nonneg B; linarith
  · have := normSq_pos.mpr h; have := normSq_nonneg A; linarith

/-- `C(A,B) = A·B̄/(|A|²+|B|²)`. -/
noncomputable def C (A B : ℂ) : ℂ := A * (starRingEnd ℂ) B / (S A B : ℂ)

/-- `D(A,B) = (|A|²−|B|²)/(|A|²+|B|²)`. -/
noncomputable def D (A B : ℂ) : ℝ := (normSq A - normSq B) / S A B

theorem C_swap (A B : ℂ) : C B A = (starRingEnd ℂ) (C A B) := by
  unfold C S
  rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, add_comm (normSq B)]
  ring

theorem D_swap (A B : ℂ) : D B A = -D A B := by
  unfold D S; rw [add_comm (normSq B)]; ring

theorem normSq_C (A B : ℂ) : normSq (C A B) = normSq A * normSq B / S A B ^ 2 := by
  unfold C
  rw [normSq_div, normSq_mul, normSq_conj, normSq_ofReal]
  ring

/-- **Conservação `4|C|² + D² = 1`.** -/
theorem conservacao {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) : 4 * normSq (C A B) + D A B ^ 2 = 1 := by
  have hS := (S_pos h).ne'
  rw [normSq_C]
  unfold D
  unfold S at hS ⊢
  field_simp
  ring

/-- **`(2 Re C, 2 Im C, D) ∈ S²`.** -/
theorem esfera {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) :
    (2 * (C A B).re) ^ 2 + (2 * (C A B).im) ^ 2 + D A B ^ 2 = 1 := by
  have := conservacao h
  rw [normSq_apply] at this
  linarith

/-- **`|C| ≤ 1/2`.** -/
theorem norm_C_le {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) : ‖C A B‖ ≤ 1 / 2 := by
  have hc := conservacao h
  have hd := sq_nonneg (D A B)
  have h4 : normSq (C A B) ≤ 1 / 4 := by linarith
  rw [normSq_eq_norm_sq] at h4
  nlinarith [norm_nonneg (C A B)]

/-- **Igualdade `|C| = 1/2` sse `|A| = |B|`.** -/
theorem norm_C_eq_half_iff {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) : ‖C A B‖ = 1 / 2 ↔ ‖A‖ = ‖B‖ := by
  have hc := conservacao h
  have hS := (S_pos h).ne'
  have key : ‖C A B‖ = 1 / 2 ↔ D A B = 0 := by
    constructor
    · intro h1
      have : normSq (C A B) = 1 / 4 := by rw [normSq_eq_norm_sq, h1]; norm_num
      have : D A B ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · intro h0
      rw [h0] at hc
      have h4 : ‖C A B‖ ^ 2 = 1 / 4 := by rw [← normSq_eq_norm_sq]; linarith
      have := norm_nonneg (C A B)
      nlinarith
  rw [key]
  unfold D
  rw [div_eq_zero_iff, or_iff_left hS, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq]
  constructor
  · intro h2; exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
  · intro h2; rw [h2]

/-- **Invariância por `(A,B) ↦ (λA, λB)`**: `C` e `D` passam ao quociente `ℂP¹` (aplicação de Hopf). -/
theorem C_smul {A B : ℂ} (lam : ℂ) (hl : lam ≠ 0) : C (lam * A) (lam * B) = C A B := by
  unfold C S
  have hl2 : (normSq lam : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.mpr hl).ne'
  rw [normSq_mul, normSq_mul, map_mul]
  have e : lam * A * ((starRingEnd ℂ) lam * (starRingEnd ℂ) B) =
      (normSq lam : ℂ) * (A * (starRingEnd ℂ) B) := by
    rw [← Complex.mul_conj lam]; ring
  rw [e]
  push_cast
  rw [← mul_add, mul_div_mul_left _ _ hl2]

theorem D_smul {A B : ℂ} (lam : ℂ) (hl : lam ≠ 0) : D (lam * A) (lam * B) = D A B := by
  unfold D S
  have hl2 : normSq lam ≠ 0 := (normSq_pos.mpr hl).ne'
  rw [normSq_mul, normSq_mul, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hl2]

/-- **Reconstrução `A/B = 2C/(1 − D)`** (`B ≠ 0`). -/
theorem reconstrucao (A : ℂ) {B : ℂ} (hB : B ≠ 0) : A / B = 2 * C A B / (1 - (D A B : ℂ)) := by
  have hS := (S_pos (Or.inr hB : A ≠ 0 ∨ B ≠ 0)).ne'
  have hnB := (normSq_pos.mpr hB).ne'
  have hr : 1 - D A B = 2 * normSq B / S A B := by
    unfold D; field_simp; unfold S; ring
  have h1D : (1 - (D A B : ℂ)) = ((2 * normSq B / S A B : ℝ) : ℂ) := by
    rw [← hr]; push_cast; rfl
  rw [h1D]
  unfold C
  have hSc : ((S A B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS
  have hnBc : ((normSq B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnB
  have hBB : B * (starRingEnd ℂ) B = ((normSq B : ℝ) : ℂ) := Complex.mul_conj B
  push_cast
  rw [eq_div_iff (by
    have : (2 : ℂ) * (normSq B : ℂ) / (S A B : ℂ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero two_ne_zero hnBc) hSc
    exact this)]
  rw [← hBB]
  field_simp


/-! ## 5. Dominância orientada e zeros estruturados -/

theorem D_fam {t : ℝ} (ht : 0 < t) (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (p q : ℝ) :
    D (fam α p t) (fam β q t) =
      (normSq α * (t ^ (p - q)) ^ 2 - normSq β) / (normSq α * (t ^ (p - q)) ^ 2 + normSq β) := by
  have hy : (0 : ℝ) < t ^ q := Real.rpow_pos_of_pos ht q
  have hnβ := normSq_pos.mpr hβ
  have hnα := normSq_nonneg α
  have hx : t ^ p = t ^ q * t ^ (p - q) := by rw [← Real.rpow_add ht]; ring_nf
  unfold D S fam
  rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, hx]
  have h1 : 0 < normSq α * (t ^ (p - q)) ^ 2 + normSq β := by
    have := normSq_nonneg α; positivity
  have h0 : 0 < normSq α * (t ^ q * t ^ (p - q) * (t ^ q * t ^ (p - q))) + normSq β * (t ^ q * t ^ q) := by
    positivity
  rw [div_eq_div_iff h0.ne' h1.ne']
  ring

/-- **`A` infinitesimal relativo a `B` (`p > q`) ⇒ `D → −1`.** -/
theorem D_tendsto_neg_one (α : ℂ) {β : ℂ} (hβ : β ≠ 0) {p q : ℝ} (h : q < p) :
    Tendsto (fun t => D (fam α p t) (fam β q t)) (𝓝[>] 0) (𝓝 (-1)) := by
  have hnβ := normSq_pos.mpr hβ
  have hu := tendsto_rpow_pos (e := p - q) (by linarith)
  have hu2 : Tendsto (fun t : ℝ => normSq α * (t ^ (p - q)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (hu.pow 2).const_mul (normSq α); simpa using this
  have hlim := (hu2.sub_const (normSq β)).div (hu2.add_const (normSq β)) (by rw [zero_add]; exact hnβ.ne')
  rw [zero_sub, zero_add, neg_div, div_self hnβ.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (D_fam ht α hβ p q).symm

/-- **`A` dominante (`p < q`) ⇒ `D → 1`.** -/
theorem D_tendsto_one {α : ℂ} (hα : α ≠ 0) (β : ℂ) {p q : ℝ} (h : p < q) :
    Tendsto (fun t => D (fam α p t) (fam β q t)) (𝓝[>] 0) (𝓝 1) := by
  have := (D_tendsto_neg_one β hα h).neg
  rw [neg_neg] at this
  refine this.congr' (Eventually.of_forall fun t => ?_)
  show -D (fam β q t) (fam α p t) = D (fam α p t) (fam β q t)
  rw [D_swap, neg_neg]

/-- **Módulos de mesma ordem (`p = q`) ⇒ `D` constante `(|α|²−|β|²)/(|α|²+|β|²)`.** -/
theorem D_const (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    D (fam α p t) (fam β p t) = D α β := by
  rw [D_fam ht α hβ, sub_self, Real.rpow_zero]
  unfold D S; ring

/-- `C → 0` sempre que `D → ±1` (`4|C|² + D² = 1`). -/
theorem C_tendsto_zero_of_D {ι : Type*} {l : Filter ι} {A B : ι → ℂ}
    (hAB : ∀ i, A i ≠ 0 ∨ B i ≠ 0) {d : ℝ} (hd : d ^ 2 = 1)
    (hD : Tendsto (fun i => D (A i) (B i)) l (𝓝 d)) :
    Tendsto (fun i => C (A i) (B i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => normSq (C (A i) (B i))) l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hD.pow 2)).div_const 4
    rw [hd, sub_self, zero_div] at h
    refine h.congr fun i => ?_
    have := conservacao (hAB i); linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : Tendsto (fun i => Real.sqrt (normSq (C (A i) (B i)))) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hn
    rw [Real.sqrt_zero] at this
    exact this
  refine h2.congr fun i => ?_
  rw [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem fam_ne_zero {α : ℂ} (hα : α ≠ 0) (p : ℝ) {t : ℝ} (ht : 0 < t) : fam α p t ≠ 0 := by
  unfold fam; exact mul_ne_zero hα (by exact_mod_cast (Real.rpow_pos_of_pos ht _).ne')

/-- **As duas orientações duais chegam ao mesmo zero de `𝒩` e de `C`, com dominâncias opostas**:
orientação 1 (`A = αt^p` infinitesimal, `B = βt^{−q}` divergente) tem `D → −1`; orientação 2
(`A = αt^{−p}`, `B = βt^q`) tem `D → 1`. -/
theorem zeros_orientados_distintos {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {p q : ℝ} (hpq : 0 < p + q) :
    (Tendsto (fun t => N (fam α p t) (fam β (-q) t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => C (fam α p t) (fam β (-q) t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => D (fam α p t) (fam β (-q) t)) (𝓝[>] 0) (𝓝 (-1))) ∧
    (Tendsto (fun t => N (fam α (-p) t) (fam β q t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => C (fam α (-p) t) (fam β q t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => D (fam α (-p) t) (fam β q t)) (𝓝[>] 0) (𝓝 1)) := by
  have hD1 := D_tendsto_neg_one α hβ (p := p) (q := -q) (by linarith)
  have hD2 := D_tendsto_one hα β (p := -p) (q := q) (by linarith)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine ⟨⟨(N_dual₁_order α hβ hpq).1, ?_, hD1⟩, ⟨(N_dual₂_order hα β hpq).1, ?_, hD2⟩⟩
  · have := C_tendsto_zero_of_D (l := 𝓝[>] (0 : ℝ)) (A := fun t => fam α p t)
      (B := fun t => if 0 < t then fam β (-q) t else 1)
      (fun t => by
        by_cases ht : 0 < t
        · exact Or.inr (by simp only [ht, ite_true]; exact fam_ne_zero hβ _ ht)
        · exact Or.inr (by simp [ht])) (by norm_num)
      (hD1.congr' (pos.mono fun t ht => by simp only [ht, ite_true]))
    exact this.congr' (pos.mono fun t ht => by simp only [ht, ite_true])
  · have := C_tendsto_zero_of_D (l := 𝓝[>] (0 : ℝ)) (A := fun t => if 0 < t then fam α (-p) t else 1)
      (B := fun t => fam β q t)
      (fun t => by
        by_cases ht : 0 < t
        · exact Or.inl (by simp only [ht, ite_true]; exact fam_ne_zero hα _ ht)
        · exact Or.inl (by simp [ht])) (by norm_num)
      (hD2.congr' (pos.mono fun t ht => by simp only [ht, ite_true]))
    exact this.congr' (pos.mono fun t ht => by simp only [ht, ite_true])

/-- Zero estruturado: trajetória `(αt^p, βt^q)`, `α, β ≠ 0`, `t → 0⁺`. -/
structure ZeroEstruturado where
  α : ℂ
  β : ℂ
  p : ℝ
  q : ℝ
  hα : α ≠ 0
  hβ : β ≠ 0

/-- Classe de dominância do zero: `−1` (dominância de `B`), `1` (de `A`) ou o valor exato quando as
ordens coincidem. -/
noncomputable def ZeroEstruturado.dominancia (z : ZeroEstruturado) : ℝ :=
  if z.q < z.p then -1 else if z.p < z.q then 1 else D z.α z.β

/-- **Classificação**: `D` converge para a dominância do zero estruturado. -/
theorem ZeroEstruturado.tendsto_D (z : ZeroEstruturado) :
    Tendsto (fun t => D (fam z.α z.p t) (fam z.β z.q t)) (𝓝[>] 0) (𝓝 z.dominancia) := by
  unfold ZeroEstruturado.dominancia
  by_cases h1 : z.q < z.p
  · rw [if_pos h1]; exact D_tendsto_neg_one z.α z.hβ h1
  · rw [if_neg h1]
    by_cases h2 : z.p < z.q
    · rw [if_pos h2]; exact D_tendsto_one z.hα z.β h2
    · rw [if_neg h2]
      have hpq : z.p = z.q := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hpq, D_const z.α z.hβ z.q ht]

end ATK.DualidadeOrientada

#print axioms ATK.DualidadeOrientada.prod_dual₁_classes
#print axioms ATK.DualidadeOrientada.ratio_re_im
#print axioms ATK.DualidadeOrientada.N_perde_escalas
#print axioms ATK.DualidadeOrientada.N_dual₂_order
#print axioms ATK.DualidadeOrientada.nu_unique
#print axioms ATK.DualidadeOrientada.norm_C_eq_half_iff
#print axioms ATK.DualidadeOrientada.esfera
#print axioms ATK.DualidadeOrientada.reconstrucao
#print axioms ATK.DualidadeOrientada.C_smul
#print axioms ATK.DualidadeOrientada.zeros_orientados_distintos
#print axioms ATK.DualidadeOrientada.ZeroEstruturado.tendsto_D
