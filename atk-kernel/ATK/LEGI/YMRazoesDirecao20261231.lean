import ATK.LEGI.Realizacoes

-- Serve a: ymB7 / ymO8 (rota Q_k da lacuna de massa). Não é baixa: mostra que as razões Q_k
-- em k finito só dão cotas SUPERIORES da lacuna, e que a cota inferior uniforme é equivalente
-- à conclusão; refuta "lacuna positiva em cada rede ⇒ lacuna uniforme".

/-! # Direção das razões espectrais Q_k (YM, rodada DUET 1)

Notação de `Realizacoes` §3: `G_k = Σ c_i x_i^k`, `Q_k = G_{k+1}/G_k`, com `c_i ≥ 0`, `x_i ≥ 0`,
`x_{j0}` o maior `x_i` de peso positivo. Já provado: `Q_k` é monótona (`ratio_mono`) e
`Q_k → x_{j0}` (`ratio_tendsto`). Com `x_i = e^{-λ_i t}`, `x_{j0} = e^{-m t}`, `m` a lacuna.

Novo aqui:
* prova: `Q_k ≤ x_{j0}` para todo `k` ⇒ `m ≤ -log(Q_k)/t`: cada `Q_k` finito é cota superior de `m`;
* prova: `-log(Q_k)/t` decresce para `m` (aproximação por cima, nunca por baixo);
* equivalência (detector de circularidade): `(∀ k, Q_k ≤ e^{-m₀ t}) ↔ m₀ ≤ m`. A cota inferior da
  lacuna pela rota Q_k é exatamente a conclusão; precisa vir de outra fonte;
* refutação: existe família de redes com lacuna `m_N > 0` para todo `N` e `inf m_N = 0`;
* prova: lacuna uniforme `m₀ ≤ m_N` passa ao limite `m₀ ≤ lim m_N` (o que falta é a uniformidade). -/

namespace ATK.LEGI.YMRazoesDirecao
open ATK.LEGI.Realizacoes Filter Topology

variable {ι : Type*}

section
variable (s : Finset ι) (c x : ι → ℝ) {j0 : ι}

theorem gen_pos (hc : ∀ i ∈ s, 0 ≤ c i) (hx : ∀ i ∈ s, 0 ≤ x i) (hj : j0 ∈ s)
    (hcj : 0 < c j0) (hxj : 0 < x j0) (k : ℕ) : 0 < gen s c x k := by
  have hle : c j0 * x j0 ^ k ≤ gen s c x k :=
    Finset.single_le_sum (f := fun i => c i * x i ^ k)
      (fun i hi => mul_nonneg (hc i hi) (pow_nonneg (hx i hi) _)) hj
  exact lt_of_lt_of_le (mul_pos hcj (pow_pos hxj _)) hle

/-- `Q_k` é monótona em `k`. -/
theorem ratio_monotone (hc : ∀ i ∈ s, 0 ≤ c i) (hx : ∀ i ∈ s, 0 ≤ x i) (hj : j0 ∈ s)
    (hcj : 0 < c j0) (hxj : 0 < x j0) :
    Monotone (fun k => gen s c x (k + 1) / gen s c x k) :=
  monotone_nat_of_le_succ fun k =>
    ratio_mono s c x hc hx k (gen_pos s c x hc hx hj hcj hxj k)
      (gen_pos s c x hc hx hj hcj hxj (k + 1))

/-- Cada `Q_k` finito fica abaixo do limite `x_{j0}`. -/
theorem ratio_le_top (hc : ∀ i ∈ s, 0 ≤ c i) (hx : ∀ i ∈ s, 0 ≤ x i) (hj : j0 ∈ s)
    (hcj : 0 < c j0) (hxj : 0 < x j0) (hmax : ∀ i ∈ s, 0 < c i → x i ≤ x j0) (k : ℕ) :
    gen s c x (k + 1) / gen s c x k ≤ x j0 :=
  (ratio_monotone s c x hc hx hj hcj hxj).ge_of_tendsto
    (ratio_tendsto s c x hc hx hj hcj hxj hmax) k

theorem ratio_pos (hc : ∀ i ∈ s, 0 ≤ c i) (hx : ∀ i ∈ s, 0 ≤ x i) (hj : j0 ∈ s)
    (hcj : 0 < c j0) (hxj : 0 < x j0) (k : ℕ) : 0 < gen s c x (k + 1) / gen s c x k :=
  div_pos (gen_pos s c x hc hx hj hcj hxj _) (gen_pos s c x hc hx hj hcj hxj _)
end

section Lacuna
variable (s : Finset ι) (c lam : ι → ℝ) {j0 : ι} {t : ℝ}

/-- `x_i = e^{-λ_i t}`. -/
noncomputable abbrev ex (t : ℝ) : ι → ℝ := fun i => Real.exp (-lam i * t)

/-- Estimador de lacuna em `k`: `m_k = -log(Q_k)/t`. -/
noncomputable def gapEst (t : ℝ) (k : ℕ) : ℝ :=
  -Real.log (gen s c (ex lam t) (k + 1) / gen s c (ex lam t) k) / t

variable (hc : ∀ i ∈ s, 0 ≤ c i) (hj : j0 ∈ s) (hcj : 0 < c j0)
  (hmax : ∀ i ∈ s, 0 < c i → ex lam t i ≤ ex lam t j0)
include hc hj hcj

include hmax in
/-- Cota SUPERIOR da lacuna por cada `Q_k`: `λ_{j0} ≤ -log(Q_k)/t`. -/
theorem gap_le_gapEst (ht : 0 < t) (k : ℕ) : lam j0 ≤ gapEst s c lam t k := by
  have hx : ∀ i ∈ s, 0 ≤ ex lam t i := fun i _ => (Real.exp_pos _).le
  have hq := ratio_le_top s c (ex lam t) hc hx hj hcj (Real.exp_pos _) hmax k
  have hp := ratio_pos s c (ex lam t) hc hx hj hcj (Real.exp_pos _) k
  have hl : Real.log (gen s c (ex lam t) (k + 1) / gen s c (ex lam t) k) ≤ -lam j0 * t := by
    have := Real.log_le_log hp hq
    simpa [ex, Real.log_exp] using this
  unfold gapEst
  rw [le_div_iff₀ ht]
  linarith

/-- Os estimadores decrescem: aproximam a lacuna por cima. -/
theorem gapEst_antitone (ht : 0 < t) : Antitone (gapEst s c lam t) := by
  intro a b hab
  have hx : ∀ i ∈ s, 0 ≤ ex lam t i := fun i _ => (Real.exp_pos _).le
  have hm := ratio_monotone s c (ex lam t) hc hx hj hcj (Real.exp_pos _) hab
  have hpa := ratio_pos s c (ex lam t) hc hx hj hcj (Real.exp_pos _) a
  unfold gapEst
  apply div_le_div_of_nonneg_right _ ht.le
  exact neg_le_neg (Real.log_le_log hpa hm)

include hmax in
/-- Detector de circularidade da rota Q_k: a cota inferior uniforme `m₀ ≤ λ_{j0}` é
equivalente a `Q_k ≤ e^{-m₀ t}` para todo `k`, isto é, à própria conclusão. -/
theorem lower_bound_iff_uniform_ratio (ht : 0 < t) (m0 : ℝ) :
    m0 ≤ lam j0 ↔ ∀ k, gen s c (ex lam t) (k + 1) / gen s c (ex lam t) k ≤ Real.exp (-m0 * t) := by
  have hx : ∀ i ∈ s, 0 ≤ ex lam t i := fun i _ => (Real.exp_pos _).le
  constructor
  · intro h k
    refine le_trans (ratio_le_top s c (ex lam t) hc hx hj hcj (Real.exp_pos _) hmax k) ?_
    exact Real.exp_le_exp.mpr (by nlinarith)
  · intro h
    have hlim := ratio_tendsto s c (ex lam t) hc hx hj hcj (Real.exp_pos _) hmax
    have hle : ex lam t j0 ≤ Real.exp (-m0 * t) := le_of_tendsto' hlim h
    have := Real.exp_le_exp.mp hle
    nlinarith
end Lacuna

/-! ## Refutação: positividade em cada rede não dá lacuna uniforme -/

/-- Família de redes `N ↦ m_N = 1/(N+1)`: lacuna positiva em toda rede. -/
noncomputable def latticeGap (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem latticeGap_pos (N : ℕ) : 0 < latticeGap N := by
  unfold latticeGap; positivity

theorem latticeGap_tendsto_zero : Tendsto latticeGap atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Não existe `m₀ > 0` uniforme para essa família. -/
theorem no_uniform_gap : ¬ ∃ m0 : ℝ, 0 < m0 ∧ ∀ N, m0 ≤ latticeGap N := by
  rintro ⟨m0, hm0, h⟩
  have := ge_of_tendsto' latticeGap_tendsto_zero h
  linarith

/-- O atalho "lacuna positiva em cada discretização ⇒ lacuna uniforme" é falso. -/
theorem pointwise_gap_not_uniform :
    ¬ ∀ g : ℕ → ℝ, (∀ N, 0 < g N) → ∃ m0 : ℝ, 0 < m0 ∧ ∀ N, m0 ≤ g N :=
  fun H => no_uniform_gap (H latticeGap latticeGap_pos)

/-- Realização espectral da família: dois níveis `λ = 0` (vácuo, peso 0) e `λ = m_N`; o
estimador Q_k recupera `m_N` exatamente em todo `k`, e mesmo assim não há uniformidade. -/
theorem lattice_ratio_exact (N k : ℕ) (t : ℝ) :
    gen (Finset.univ : Finset (Fin 1)) (fun _ => 1) (fun _ => Real.exp (-latticeGap N * t)) (k + 1) /
      gen (Finset.univ : Finset (Fin 1)) (fun _ => 1) (fun _ => Real.exp (-latticeGap N * t)) k =
      Real.exp (-latticeGap N * t) := by
  simp only [gen, Finset.univ_unique, Finset.sum_singleton, one_mul, pow_succ]
  field_simp

/-- O que a rota precisa: uma cota uniforme `m₀ ≤ m_N`, que então passa ao limite. -/
theorem uniform_gap_passes_to_limit {g : ℕ → ℝ} {m m0 : ℝ} (hg : Tendsto g atTop (𝓝 m))
    (h : ∀ N, m0 ≤ g N) : m0 ≤ m :=
  ge_of_tendsto' hg h

#print axioms gen_pos
#print axioms ratio_monotone
#print axioms ratio_le_top
#print axioms gap_le_gapEst
#print axioms gapEst_antitone
#print axioms lower_bound_iff_uniform_ratio
#print axioms no_uniform_gap
#print axioms pointwise_gap_not_uniform
#print axioms lattice_ratio_exact
#print axioms uniform_gap_passes_to_limit
end ATK.LEGI.YMRazoesDirecao
