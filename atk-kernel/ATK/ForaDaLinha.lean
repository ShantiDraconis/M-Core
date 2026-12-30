import ATK.BLEulerMaclaurin
import ATK.LURNI
import ATK.ZetaRegiao
import ATK.RiemannStates

/-!
# ATK — Os zeros fora da linha crítica: o anti-produto material de RH

O teorema que **supõe** que existem zeros fora da linha e diz o que eles teriam de satisfazer.
Tudo aqui é incondicional; nada afirma que tais zeros existam ou não existam.

* `ZeroFora`: o tipo das testemunhas (zeros na faixa com `Re ρ ≠ 1/2`);
* `riemann_iff_vazio`, `nao_riemann_iff`: **RH ⟺ o tipo é vazio**; `¬RH ⟺ existe testemunha`
  (anti-produto completo);
* `evita`: um zero fora da linha **evita** a reta crítica, o eixo real, a faixa baixa
  `|Im ρ| < √3/2` e as bordas `Re ρ ≤ c(t)`, `Re ρ ≥ 1 − c(t)` (`ZetaRegiao`);
* `quarteto_fora`: ele vem com mais três (`1 − ρ`, `ρ̄`, `1 − ρ̄`), **quatro zeros fora da linha
  distintos** — o parâmetro de **tensão** (`s ↦ 1 − s`) e de **torção** (`s ↦ 1 − s̄`);
* `piso_DN`: **condensação** — um zero `ρ` com `1/2 < Re ρ < 1` força
  `D_N ≥ m(ρ)²` para **todo** `N`, `m(ρ) = 1/(|ρ|(1/√(2σ−1) + 1/(1−σ)))`, `σ = Re ρ`;
* `finito_de_zero_fora`: logo `D_N` fica no estado `finito` (limite `≥ m(ρ)² > 0`): o zero
  fora da linha se **materializa** como um piso positivo da distância de Báez-Duarte.

Leitura: a família de Báez-Duarte (produto `D_N → 0 ⇒ RH`, já provado) e a contra-família dos zeros
fora da linha (anti-produto) são as duas metades da mesma lacuna O1.
-/

open Complex Set Filter Topology

namespace ATK.ForaDaLinha

open ATK.ZetaSimetria ATK.ZetaRetangulo ATK.ZetaRegiao ATK.BaezDuarteBridge
  ATK.Conditional.Riemann ATK.RiemannStates ATK.IndeterminacyStates ATK.RiemannConcrete

/-- Testemunha que refutaria RH: um zero não trivial fora da reta crítica. -/
def ZeroFora : Type := {ρ : ℂ // ρ ∈ Z ∧ ρ.re ≠ 1 / 2}

/-- **RH ⟺ não há zero fora da linha.** -/
theorem riemann_iff_vazio : RiemannHypothesis ↔ IsEmpty ZeroFora := by
  rw [riemann_iff_torcao]
  constructor
  · intro h
    exact ⟨fun ρ => ρ.2.2 ((torcao_fixo_iff _).mp (h _ ρ.2.1))⟩
  · intro h s hs
    by_contra hne
    exact h.false ⟨s, hs, fun hre => hne ((torcao_fixo_iff s).mpr hre)⟩

/-- **¬RH ⟺ existe zero fora da linha** (o anti-produto é completo). -/
theorem nao_riemann_iff : ¬ RiemannHypothesis ↔ Nonempty ZeroFora := by
  rw [riemann_iff_vazio, not_isEmpty_iff]

/-- Um zero fora da linha **evita**: a reta crítica, o eixo real, a faixa baixa e as duas bordas. -/
theorem evita (ρ : ZeroFora) :
    ρ.1.re ≠ 1 / 2 ∧ ρ.1.im ≠ 0 ∧ 3 / 4 ≤ ρ.1.im ^ 2 ∧
      1 / (256 * A ρ.1.im) < ρ.1.re ∧ ρ.1.re < 1 - 1 / (256 * A ρ.1.im) :=
  ⟨ρ.2.2, im_ne_zero_of_mem_Z ρ.2.1, sem_zeros_ate_altura _ ρ.2.1,
    (faixa_estreitada _ ρ.2.1).1, (faixa_estreitada _ ρ.2.1).2⟩

/-- A tensão de um zero fora da linha é um zero fora da linha. -/
def ZeroFora.tensao (ρ : ZeroFora) : ZeroFora :=
  ⟨ATK.ZetaSimetria.tensao ρ.1, tensao_mem_Z ρ.2.1, by
    rw [re_tensao]; intro h; apply ρ.2.2; linarith⟩

/-- O espelho de um zero fora da linha é um zero fora da linha. -/
noncomputable def ZeroFora.espelho (ρ : ZeroFora) : ZeroFora :=
  ⟨ATK.ZetaSimetria.espelho ρ.1, espelho_mem_Z ρ.2.1, by
    unfold ATK.ZetaSimetria.espelho; simpa using ρ.2.2⟩

/-- A torção de um zero fora da linha é um zero fora da linha. -/
noncomputable def ZeroFora.torcao (ρ : ZeroFora) : ZeroFora :=
  ⟨ATK.ZetaSimetria.torcao ρ.1, torcao_mem_Z ρ.2.1, by
    rw [re_torcao]; intro h; apply ρ.2.2; linarith⟩

/-- **Quarteto**: `ρ, 1 − ρ, ρ̄, 1 − ρ̄` são quatro zeros fora da linha, dois a dois distintos. -/
theorem quarteto_fora (ρ : ZeroFora) :
    ρ.1 ≠ ρ.tensao.1 ∧ ρ.1 ≠ ρ.espelho.1 ∧ ρ.1 ≠ ρ.torcao.1 ∧ ρ.espelho.1 ≠ ρ.tensao.1 ∧
      ρ.espelho.1 ≠ ρ.torcao.1 ∧ ρ.tensao.1 ≠ ρ.torcao.1 := by
  obtain ⟨hesp, hten, _, hoff⟩ := quarteto ρ.2.1
  obtain ⟨htor, h1, h2, h3⟩ := hoff ρ.2.2
  exact ⟨fun h => hten h.symm, fun h => hesp h.symm, fun h => htor h.symm, h1, h2, h3⟩

/-- Sempre existe um representante no lado direito `1/2 < Re ρ < 1`. -/
theorem lado_direito (ρ : ZeroFora) : ∃ σ ∈ Z, 1 / 2 < σ.re := by
  rcases lt_or_gt_of_ne ρ.2.2 with h | h
  · exact ⟨_, tensao_mem_Z ρ.2.1, by rw [re_tensao]; linarith⟩
  · exact ⟨ρ.1, ρ.2.1, h⟩

/-- O parâmetro de condensação `m(ρ)`. -/
noncomputable def m (ρ : ℂ) : ℝ :=
  1 / (‖ρ‖ * (1 / Real.sqrt (2 * ρ.re - 1) + 1 / (1 - ρ.re)))

theorem m_pos {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1) : 0 < m ρ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
  have ha : 0 < Real.sqrt (2 * ρ.re - 1) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < 1 - ρ.re := by linarith
  unfold m
  have : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  positivity

/-- **Condensação**: um zero com `1/2 < Re ρ < 1` força `residualSq N c ≥ m(ρ)²` para todo `N, c`. -/
theorem piso_residual {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    {N : ℕ} (c : Fin N → ℝ) : m ρ ^ 2 ≤ residualSq N c := by
  set R := residualSq N c with hRdef
  set sa := Real.sqrt (2 * ρ.re - 1) with hsa
  set b := 1 - ρ.re with hbdef
  have hρ : ρ ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
  have hnorm : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hsa0 : 0 < sa := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := by linarith
  have hR0 : 0 ≤ R := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hm := m_pos h0 h1
  set mm := m ρ with hmm
  have hK : mm * (1 / sa + 1 / b) = 1 / ‖ρ‖ := by
    rw [hmm, m, ← hsa, ← hbdef]; field_simp
  by_contra hlt
  have hlt' : R < mm ^ 2 := not_le.mp hlt
  have hsq : Real.sqrt R < mm := by
    rw [show mm = Real.sqrt (mm ^ 2) from (Real.sqrt_sq hm.le).symm]
    exact Real.sqrt_lt_sqrt hR0 hlt'
  set l := 1 / (mm * sa) with hl
  have hl0 : 0 < l := by positivity
  have hkey := key_ineq c h0 h1 hz hl0
  have ha2 : 2 * ρ.re - 1 = sa ^ 2 := by rw [hsa, Real.sq_sqrt (by linarith)]
  have e1 : l * R < mm / sa := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) hsa0]
    nlinarith
  have e2 : 1 / (l * (2 * ρ.re - 1)) = mm / sa := by
    rw [ha2, hl]; field_simp
  have e3 : Real.sqrt R / (1 - ρ.re) < mm / b := by
    rw [← hbdef]; exact div_lt_div_of_pos_right hsq hb0
  have hfinal : (l * R + 1 / (l * (2 * ρ.re - 1))) / 2 + Real.sqrt R / (1 - ρ.re) <
      mm * (1 / sa + 1 / b) := by
    rw [e2]
    have : mm * (1 / sa + 1 / b) = mm / sa + mm / b := by ring
    rw [this]; linarith
  rw [hK] at hfinal
  linarith

/-- **Condensação**: `D_N ≥ m(ρ)²` para todo `N`. -/
theorem piso_DN {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1) (N : ℕ) :
    m ρ ^ 2 ≤ DN N :=
  le_ciInf fun c => piso_residual hz h0 h1 c

/-- Todo zero fora da linha condensa: existe `μ > 0` com `D_N ≥ μ` para todo `N`. -/
theorem condensacao (ρ : ZeroFora) : ∃ μ : ℝ, 0 < μ ∧ ∀ N, μ ≤ DN N := by
  obtain ⟨σ, hσ, hre⟩ := lado_direito ρ
  exact ⟨m σ ^ 2, by have := m_pos hre hσ.2.2; positivity, piso_DN hσ.1 hre hσ.2.2⟩

/-- **Materialização**: um zero fora da linha põe `D_N` no estado `finito`. -/
theorem finito_de_zero_fora (ρ : ZeroFora) : Comporta atTop DN Estado7.finito := by
  obtain ⟨μ, hμ, hle⟩ := condensacao ρ
  rw [estado_DN_finito_iff]
  exact lt_of_lt_of_le hμ (le_ciInf hle)

/-- `¬RH ⇒ D_N` no estado `finito` (a direção incondicional; a recíproca é a necessidade de
Báez-Duarte, não formalizada). -/
theorem finito_de_nao_riemann (h : ¬ RiemannHypothesis) : Comporta atTop DN Estado7.finito := by
  obtain ⟨ρ⟩ := nao_riemann_iff.mp h
  exact finito_de_zero_fora ρ


/-- Positive exact energy floor obtained by orthogonal head/tail
    partition before applying the Mellin inequality. -/
noncomputable def energyFloor (ρ : ℂ) : ℝ :=
  1 / (‖ρ‖ ^ 2 * (1 / (2 * ρ.re - 1) + (1 / (1 - ρ.re)) ^ 2))

theorem energyFloor_pos {ρ : ℂ} (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) :
    0 < energyFloor ρ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  have hb : 0 < 1-ρ.re := by linarith
  unfold energyFloor
  positivity

/-- Optimizing the single Young parameter gives a stronger lower bound
    on every residual of the original finite approximation problem. -/
theorem energyFloor_residual {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) {N : ℕ} (c : Fin N → ℝ) :
    energyFloor ρ ≤ residualSq N c := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  have hb : 0 < 1-ρ.re := by linarith
  set K : ℝ := 1/(2*ρ.re-1)+(1/(1-ρ.re))^2 with hK
  have hk : 0 < K := by rw [hK]; positivity
  have hlpos : 0 < K*‖ρ‖ := mul_pos hk hn
  have hh := key_ineq_energy_partition c h0 h1 hz hlpos
  rw [←hK] at hh
  have he : K/(K*‖ρ‖) = 1/‖ρ‖ := by field_simp
  rw [he] at hh
  have hmul : 1/‖ρ‖ ≤ (K*‖ρ‖)*residualSq N c := by linarith
  have h := mul_le_mul_of_nonneg_right hmul hn.le
  rw [div_mul_cancel₀ _ hn.ne'] at h
  unfold energyFloor
  rw [←hK]
  apply (div_le_iff₀ (show 0 < ‖ρ‖^2*K by positivity)).2
  nlinarith only [h]

theorem energyFloor_DN {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) (N : ℕ) :
    energyFloor ρ ≤ DN N :=
  le_ciInf fun c => energyFloor_residual hz h0 h1 c

/-- Every actual counterexample would force the new certified floor,
    uniformly over all approximation dimensions. -/
theorem condensacao_energy (ρ : ZeroFora) : ∃ μ : ℝ, 0 < μ ∧ ∀ N, μ ≤ DN N := by
  obtain ⟨σ,hσ,hre⟩ := lado_direito ρ
  exact ⟨energyFloor σ,energyFloor_pos hre hσ.2.2,energyFloor_DN hσ.1 hre hσ.2.2⟩

/-- The refined floor strictly exceeds the former floor for every
    point in the open right half of the critical strip. -/
theorem energyFloor_strictly_improves {ρ : ℂ}
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) :
    m ρ ^ 2 < energyFloor ρ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  have hb : 0 < 1-ρ.re := by linarith
  set a := 1/Real.sqrt (2*ρ.re-1) with haDef
  set b := 1/(1-ρ.re) with hbDef
  have haPos : 0 < a := by rw [haDef]; positivity
  have hbPos : 0 < b := by rw [hbDef]; positivity
  have ha2 : a^2 = 1/(2*ρ.re-1) := by
    rw [haDef,div_pow,one_pow,Real.sq_sqrt ha.le]
  have hK : 1/(2*ρ.re-1)+(1/(1-ρ.re))^2 = a^2+b^2 := by rw [ha2,hbDef]
  have hlt : a^2+b^2 < (a+b)^2 := by nlinarith [mul_pos haPos hbPos]
  have hden : ‖ρ‖^2*(a^2+b^2) < ‖ρ‖^2*(a+b)^2 :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have hp : 0 < ‖ρ‖^2*(a^2+b^2) := by positivity
  have hs : 0 < ‖ρ‖^2*(a+b)^2 := by positivity
  unfold m energyFloor
  rw [←haDef,←hbDef,hK]
  have hm : (1/(‖ρ‖*(a+b)))^2 = 1/(‖ρ‖^2*(a+b)^2) := by
    rw [div_pow,one_pow,mul_pow]
  rw [hm]
  exact one_div_lt_one_div_of_lt hp hden

#print axioms energyFloor_pos
#print axioms energyFloor_residual
#print axioms energyFloor_DN
#print axioms condensacao_energy
#print axioms energyFloor_strictly_improves


/-- A single finite genuine coefficient vector can exclude this point
    as a zero, using the sharper exact threshold. -/
theorem nonzero_of_finite_energy_certificate {ρ : ℂ}
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) {N : ℕ} (c : Fin N → ℝ)
    (h : residualSq N c < energyFloor ρ) : riemannZeta ρ ≠ 0 := by
  intro hz
  exact (not_lt_of_ge (energyFloor_residual hz h0 h1 c)) h

/-- Direct obstruction to the signed compression budget of PR426:
    no choice of weight can defeat a genuine off-line zero by merely
    assigning a smaller error. -/
theorem energyFloor_signed_budget {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    energyFloor ρ * (1 + ∑ n ∈ Finset.range N, a n) ≤
      DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n := by
  have hA : 0 ≤ ∑ n ∈ Finset.range N, a n :=
    Finset.sum_nonneg fun n _ => ha n
  exact (mul_le_mul_of_nonneg_right (energyFloor_DN hz h0 h1 N)
    (show 0 ≤ 1 + ∑ n ∈ Finset.range N, a n by linarith)).trans
      (DN_weighted_error_budget a (DN_exactError a) ha
        (DN_exactError_recurrence a) N)

#print axioms nonzero_of_finite_energy_certificate
#print axioms energyFloor_signed_budget


/-- Phase-sensitive floor for the true reciprocal residual.
    The complex tail integral retains |1-ρ| rather than discarding Im ρ. -/
noncomputable def phaseEnergyFloor (ρ : ℂ) : ℝ :=
  1 / (‖ρ‖ ^ 2 * (1 / (2 * ρ.re - 1) + (1 / ‖1-ρ‖) ^ 2))

theorem phaseEnergyFloor_pos {ρ : ℂ} (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) :
    0 < phaseEnergyFloor ρ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  unfold phaseEnergyFloor
  positivity

theorem phaseEnergyFloor_residual {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) {N : ℕ} (c : Fin N → ℝ) :
    phaseEnergyFloor ρ ≤ residualSq N c := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  set K : ℝ := 1/(2*ρ.re-1)+(1/‖1-ρ‖)^2 with hK
  have hk : 0 < K := by rw [hK]; positivity
  have hlpos : 0 < K*‖ρ‖ := mul_pos hk hn
  have hh := key_ineq_complex_tail c h0 h1 hz hlpos
  rw [←hK] at hh
  have he : K/(K*‖ρ‖) = 1/‖ρ‖ := by field_simp
  rw [he] at hh
  have hmul : 1/‖ρ‖ ≤ (K*‖ρ‖)*residualSq N c := by linarith
  have h := mul_le_mul_of_nonneg_right hmul hn.le
  rw [div_mul_cancel₀ _ hn.ne'] at h
  unfold phaseEnergyFloor
  rw [←hK]
  apply (div_le_iff₀ (show 0 < ‖ρ‖^2*K by positivity)).2
  nlinarith only [h]

theorem phaseEnergyFloor_DN {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) (N : ℕ) :
    phaseEnergyFloor ρ ≤ DN N :=
  le_ciInf fun c => phaseEnergyFloor_residual hz h0 h1 c

/-- The phase-sensitive threshold strictly improves PR429 whenever
    there is a nonzero imaginary component, as every strip zero has. -/
theorem phaseEnergyFloor_strict_improvement {ρ : ℂ}
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im ≠ 0) :
    energyFloor ρ < phaseEnergyFloor ρ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have ha : 0 < 2*ρ.re-1 := by linarith
  have hb : 0 < 1-ρ.re := by linarith
  have hsq : ‖1-ρ‖^2 = (1-ρ.re)^2 + ρ.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have hlt : (1-ρ.re)^2 < ‖1-ρ‖^2 := by
    rw [hsq]
    nlinarith [sq_pos_of_ne_zero him]
  have hinv : (1/‖1-ρ‖)^2 < (1/(1-ρ.re))^2 := by
    rw [one_div_pow,one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) hlt
  have hden : ‖ρ‖^2*(1/(2*ρ.re-1)+(1/‖1-ρ‖)^2) <
      ‖ρ‖^2*(1/(2*ρ.re-1)+(1/(1-ρ.re))^2) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  unfold energyFloor phaseEnergyFloor
  exact one_div_lt_one_div_of_lt (by positivity) hden

theorem phaseEnergyFloor_strict_at_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) :
    energyFloor ρ < phaseEnergyFloor ρ :=
  phaseEnergyFloor_strict_improvement h0 h1
    (im_ne_zero_of_mem_Z (show ρ ∈ Z from ⟨hz,by linarith,h1⟩))

/-- One finite residual with a rigorous upper bound below this phase-aware
    threshold excludes the tested complex point (not all of the strip). -/
theorem nonzero_of_phase_energy_certificate {ρ : ℂ}
    (h0 : 1/2 < ρ.re) (h1 : ρ.re < 1) {N : ℕ} (c : Fin N → ℝ)
    (h : residualSq N c < phaseEnergyFloor ρ) : riemannZeta ρ ≠ 0 := by
  intro hz
  exact (not_lt_of_ge (phaseEnergyFloor_residual hz h0 h1 c)) h

#print axioms phaseEnergyFloor_pos
#print axioms phaseEnergyFloor_residual
#print axioms phaseEnergyFloor_DN
#print axioms phaseEnergyFloor_strict_improvement
#print axioms phaseEnergyFloor_strict_at_zero
#print axioms nonzero_of_phase_energy_certificate


/-- Uniform threshold on a right-strip subset bounded by |ρ| ≤ R and
    separated from the critical line by δ. The actual certified lower
    height |Im ρ|² ≥ 3/4 controls the phase-sensitive tail term by 4/3.
    There is no artificial cutoff at Re ρ = 1. -/
noncomputable def phaseBoxFloor (δ R : ℝ) : ℝ :=
  1/(R^2*(1/(2*δ)+4/3))

theorem phaseBoxFloor_pos {δ R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    0 < phaseBoxFloor δ R := by unfold phaseBoxFloor; positivity

theorem phaseBoxFloor_le_DN {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {δ R : ℝ} (hd : 0 < δ) (hR : 0 < R)
    (hσ : 1/2+δ ≤ ρ.re) (h1 : ρ.re < 1) (hsize : ‖ρ‖ ≤ R) (N : ℕ) :
    phaseBoxFloor δ R ≤ DN N := by
  have h0 : 1/2 < ρ.re := by linarith
  have hρ : ρ ≠ 0 := by intro h; rw [h,zero_re] at h0; linarith
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hmem : ρ ∈ Z := ⟨hz,by linarith,h1⟩
  have hγ := sem_zeros_ate_altura ρ hmem
  have hsq : ‖1-ρ‖^2 = (1-ρ.re)^2 + ρ.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have hden : (3:ℝ)/4 ≤ ‖1-ρ‖^2 := by rw [hsq]; nlinarith [sq_nonneg (1-ρ.re)]
  have htail : (1/‖1-ρ‖)^2 ≤ (4:ℝ)/3 := by
    rw [one_div_pow]
    calc 1/‖1-ρ‖^2 ≤ 1/((3:ℝ)/4) :=
      one_div_le_one_div_of_le (by norm_num) hden
      _ = _ := by norm_num
  have hh : 1/(2*ρ.re-1) ≤ 1/(2*δ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hk : 1/(2*ρ.re-1)+(1/‖1-ρ‖)^2 ≤ 1/(2*δ)+4/3 :=
    add_le_add hh htail
  have ha : 0 < 2*ρ.re-1 := by linarith
  have hprod : ‖ρ‖^2*(1/(2*ρ.re-1)+(1/‖1-ρ‖)^2) ≤
      R^2*(1/(2*δ)+4/3) :=
    mul_le_mul (pow_le_pow_left₀ hn.le hsize 2) hk (by positivity) (by positivity)
  have hf : phaseBoxFloor δ R ≤ phaseEnergyFloor ρ := by
    unfold phaseBoxFloor phaseEnergyFloor
    exact one_div_le_one_div_of_le (by positivity) hprod
  exact hf.trans (phaseEnergyFloor_DN hz h0 h1 N)

/-- A finite exact coefficient energy bound excludes an entire right-hand
    region, with explicit δ and R, rather than only one complex point. -/
theorem phaseBox_zero_free {δ R : ℝ} (hd : 0 < δ) (hR : 0 < R)
    {N : ℕ} (c : Fin N → ℝ) (hc : residualSq N c < phaseBoxFloor δ R) :
    ∀ ρ : ℂ, 1/2+δ ≤ ρ.re → ρ.re < 1 → ‖ρ‖ ≤ R → riemannZeta ρ ≠ 0 := by
  intro ρ hσ h1 hsize hz
  exact (not_lt_of_ge ((phaseBoxFloor_le_DN hz hd hR hσ h1 hsize N).trans
    (DN_le_residualSq N c))) hc

#print axioms phaseBoxFloor_pos
#print axioms phaseBoxFloor_le_DN
#print axioms phaseBox_zero_free

end ATK.ForaDaLinha

#print axioms ATK.ForaDaLinha.riemann_iff_vazio
#print axioms ATK.ForaDaLinha.nao_riemann_iff
#print axioms ATK.ForaDaLinha.evita
#print axioms ATK.ForaDaLinha.quarteto_fora
#print axioms ATK.ForaDaLinha.lado_direito
#print axioms ATK.ForaDaLinha.m_pos
#print axioms ATK.ForaDaLinha.piso_residual
#print axioms ATK.ForaDaLinha.piso_DN
#print axioms ATK.ForaDaLinha.condensacao
#print axioms ATK.ForaDaLinha.finito_de_zero_fora
#print axioms ATK.ForaDaLinha.finito_de_nao_riemann

namespace ATK.ForaDaLinha
open ATK.ZetaSimetria ATK.LURNI

/-- The signed projection is intrinsically nonzero on every genuine
off-line witness, without assuming its real part or its magnitude. -/
theorem ZeroFora.reflection_dominance_ne (ρ : ZeroFora) :
    dualD ρ.1 (1-ρ.1) ≠ 0 :=
  fun h => ρ.2.2 ((reflection_dualD_zero_iff _).mp h)

theorem ZeroFora.reflection_product_im_ne (ρ : ZeroFora) :
    (ρ.1*(1-ρ.1)).im ≠ 0 :=
  fun h => ρ.2.2 ((reflection_product_im_zero_iff (im_ne_zero_of_mem_Z ρ.2.1)).mp h)

/-- The original zero set is retained; this representation neither
presupposes the critical line nor identifies canceling shifted functions
with the zeros of riemannZeta. -/
theorem riemann_iff_reflection_neutral :
    RiemannHypothesis ↔ ∀ s ∈ Z, dualD s (1-s) = 0 := by
  rw [riemann_iff_vazio]
  constructor
  · intro h s hs
    by_contra hn
    exact h.false ⟨s,hs,fun he => hn ((reflection_dualD_zero_iff s).mpr he)⟩
  · intro h
    exact ⟨fun ρ => ρ.reflection_dominance_ne (h ρ.1 ρ.2.1)⟩

theorem riemann_iff_reflection_product_real :
    RiemannHypothesis ↔ ∀ s ∈ Z, (s*(1-s)).im = 0 := by
  rw [riemann_iff_reflection_neutral]
  exact ⟨fun h s hs => (reflection_product_im_zero_iff (im_ne_zero_of_mem_Z hs)).mpr
    ((reflection_dualD_zero_iff s).mp (h s hs)),
    fun h s hs => (reflection_dualD_zero_iff s).mpr
      ((reflection_product_im_zero_iff (im_ne_zero_of_mem_Z hs)).mp (h s hs))⟩

#print axioms ZeroFora.reflection_dominance_ne
#print axioms ZeroFora.reflection_product_im_ne
#print axioms riemann_iff_reflection_neutral
#print axioms riemann_iff_reflection_product_real
end ATK.ForaDaLinha

namespace ATK.ForaDaLinha
open ATK.LURNI

/-- Parameterization by real A,B and the imaginary ordinate t, without
preassigning the real part. The original complex point is preserved. -/
noncomputable def ratioPoint (A B t : ℝ) : ℂ := ⟨A/B,t⟩

noncomputable def quartetMass (A B t : ℝ) : ℝ :=
  A^2+(B-A)^2+2*B^2*t^2

theorem quartetMass_pos {A B t : ℝ} (hb : B ≠ 0) :
    0 < quartetMass A B t := by
  have h : 0 < A^2+(B-A)^2 := by
    apply realMass_pos
    by_cases hA : A=0
    · exact Or.inr (by simpa [hA] using hb)
    · exact Or.inl hA
  unfold quartetMass
  nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg t)]

theorem ratioPoint_mass {A B t : ℝ} (hb : B ≠ 0) :
    dualMass (ratioPoint A B t) (1-ratioPoint A B t) =
      quartetMass A B t / B^2 := by
  unfold dualMass ratioPoint quartetMass
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  field_simp [hb]
  <;> ring

theorem ratioPoint_dominance {A B t : ℝ} (hb : B ≠ 0) :
    dualD (ratioPoint A B t) (1-ratioPoint A B t) = B*(2*A-B)/quartetMass A B t := by
  have hm := (quartetMass_pos (A:=A) (t:=t) hb).ne'
  unfold dualD
  rw [reflected_norm_difference,ratioPoint_mass hb]
  change (2*(A/B)-1)/(quartetMass A B t/B^2) = _
  field_simp [hb,hm]
  <;> ring

theorem ratioPoint_product_real {A B t : ℝ} (hb : B ≠ 0) :
    (ratioPoint A B t*(1-ratioPoint A B t)).re =
      (A*(B-A)+B^2*t^2)/B^2 := by
  unfold ratioPoint
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  field_simp [hb]
  <;> ring

theorem ratioPoint_product_imag {A B t : ℝ} (hb : B ≠ 0) :
    (ratioPoint A B t*(1-ratioPoint A B t)).im =
      B*t*(B-2*A)/B^2 := by
  rw [reflection_product_im]
  change t*(1-2*(A/B)) = _
  field_simp [hb]
  <;> ring

theorem ratioPoint_dualC_imag {A B t : ℝ} (hb : B ≠ 0) :
    (dualC (ratioPoint A B t) (1-ratioPoint A B t)).im =
      B^2*t/quartetMass A B t := by
  have hm := (quartetMass_pos (A:=A) (t:=t) hb).ne'
  unfold dualC
  rw [Complex.div_ofReal_im,ratioPoint_mass hb,Complex.star_def]
  simp only [ratioPoint,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  field_simp [hb,hm]
  <;> ring

theorem ratioPoint_dualC_real {A B t : ℝ} (hb : B ≠ 0) :
    (dualC (ratioPoint A B t) (1-ratioPoint A B t)).re =
      (A*(B-A)-B^2*t^2)/quartetMass A B t := by
  have hm := (quartetMass_pos (A:=A) (t:=t) hb).ne'
  unfold dualC
  rw [Complex.div_ofReal_re,ratioPoint_mass hb,Complex.star_def]
  simp only [ratioPoint,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  field_simp [hb,hm]
  <;> ring

/-- Reflection identifies the same invariant product exactly, whereas
conjugation gives its complex conjugate. -/
theorem ratio_quartet_product_reflection {A B t : ℝ} (hb : B ≠ 0) :
    ratioPoint (B-A) B (-t) *(1-ratioPoint (B-A) B (-t)) =
      ratioPoint A B t *(1-ratioPoint A B t) := by
  apply Complex.ext
  · simp only [ratioPoint_product_real hb]
    ring
  · simp only [ratioPoint_product_imag hb]
    ring

theorem ratio_quartet_product_conjugation {A B t : ℝ} (hb : B ≠ 0) :
    ratioPoint A B (-t) *(1-ratioPoint A B (-t)) =
      star (ratioPoint A B t *(1-ratioPoint A B t)) := by
  apply Complex.ext
  · rw [Complex.star_def,Complex.conj_re,ratioPoint_product_real hb,ratioPoint_product_real hb]
    ring
  · rw [Complex.star_def,Complex.conj_im,ratioPoint_product_imag hb,ratioPoint_product_imag hb]
    ring

theorem ratioPoint_neutral_iff {A B t : ℝ} (hb : B ≠ 0) :
    dualD (ratioPoint A B t) (1-ratioPoint A B t) = 0 ↔ 2*A=B := by
  rw [ratioPoint_dominance hb,div_eq_zero_iff,or_iff_left (quartetMass_pos (A:=A) (t:=t) hb).ne',
    mul_eq_zero,or_iff_right hb,sub_eq_zero]

#print axioms quartetMass_pos
#print axioms ratioPoint_mass
#print axioms ratioPoint_dominance
#print axioms ratioPoint_product_real
#print axioms ratioPoint_product_imag
#print axioms ratioPoint_dualC_imag
#print axioms ratioPoint_dualC_real
#print axioms ratio_quartet_product_reflection
#print axioms ratio_quartet_product_conjugation
#print axioms ratioPoint_neutral_iff
end ATK.ForaDaLinha

namespace ATK.ForaDaLinha
open ATK.ZetaSimetria

/-- Exact parameterized class, with imaginary ordinate not fixed
in advance and the real coordinate A/B left free. -/
def RatioOffLine (A B t : ℝ) : Prop :=
  B≠0 ∧ 0<A/B ∧ A/B<1 ∧ 2*A≠B ∧ riemannZeta (ratioPoint A B t)=0

noncomputable def ratioOffLine_to_original {A B t : ℝ} (h : RatioOffLine A B t) : ZeroFora := by
  rcases h with ⟨hb,hp,hu,hd,hz⟩
  refine ⟨ratioPoint A B t,⟨hz,hp,hu⟩,?_⟩
  intro hr
  apply hd
  change A/B=1/2 at hr
  have hh := (div_eq_iff hb).mp hr
  linarith

/-- The nonzero ordinate is derived from the original strip-zero condition,
so it is not an independent hypothesis of RatioOffLine. -/
theorem ratioOffLine_imag_ne {A B t : ℝ} (h : RatioOffLine A B t) : t≠0 :=
  im_ne_zero_of_mem_Z (ratioOffLine_to_original h).2.1

theorem not_RH_iff_ratioOffLine :
    ¬ RiemannHypothesis ↔ ∃ A B t : ℝ, RatioOffLine A B t := by
  rw [nao_riemann_iff]
  constructor
  · rintro ⟨s⟩
    refine ⟨s.1.re,1,s.1.im,by norm_num,by simpa using s.2.1.2.1,by simpa using s.2.1.2.2,?_ ,?_⟩
    · intro h
      apply s.2.2
      linarith
    · have he : ratioPoint s.1.re 1 s.1.im = s.1 := by
        apply Complex.ext <;> simp [ratioPoint]
      rw [he]
      exact s.2.1.1
  · rintro ⟨A,B,t,h⟩
    exact ⟨ratioOffLine_to_original h⟩

#print axioms ratioOffLine_to_original
#print axioms ratioOffLine_imag_ne
#print axioms not_RH_iff_ratioOffLine
end ATK.ForaDaLinha

namespace ATK.ForaDaLinha
open ATK.BLEulerMaclaurin

/-- Preserve the actual real ratio, imaginary ordinate and the exact
normalisation constant in the signed eta tail. -/
theorem ratioPoint_norm_exact {A B t : ℝ} (hb : B≠0) :
    ‖ratioPoint A B t‖ = Real.sqrt (A^2+B^2*t^2)/|B| := by
  have hnn : 0≤A^2+B^2*t^2 := by positivity
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (A/B)*(A/B)+t*t = (Real.sqrt (A^2+B^2*t^2)/|B|)^2
  rw [div_pow,Real.sq_sqrt hnn,sq_abs]
  field_simp [hb]
  <;> ring

theorem ratioPoint_etaBudget_exact {A B t : ℝ} (hσ : 0<A/B) (hb : B≠0) (N : ℕ) :
    etaTailBudget N (ratioPoint A B t) =
      (Real.sqrt (A^2+B^2*t^2)/|A|)*((2*N+1:ℕ):ℝ)^(-(A/B)) := by
  have ha : A≠0 := by
    intro h
    simp [h] at hσ
  have hratio : |A|/|B|=A/B := by rw [←abs_div,abs_of_pos hσ]
  have hconst : ‖ratioPoint A B t‖/(A/B) = Real.sqrt (A^2+B^2*t^2)/|A| := by
    rw [ratioPoint_norm_exact hb,←hratio]
    field_simp [abs_ne_zero.mpr ha,abs_ne_zero.mpr hb]
  unfold etaTailBudget
  change ‖ratioPoint A B t‖*((2*N+1:ℕ):ℝ)^(-(A/B))/(A/B) = _
  calc _ = (‖ratioPoint A B t‖/(A/B))*((2*N+1:ℕ):ℝ)^(-(A/B)) := by ring
    _ = _ := by rw [hconst]

/-- The exact class of genuine off-line zeros can be searched without
knowing A/B in advance. Every finite inequality is necessary and their
universal conjunction is sufficient, by the proved eta tail. -/
theorem ratioOffLine_iff_eta_tests {A B t : ℝ} :
    RatioOffLine A B t ↔
      B≠0 ∧ 0<A/B ∧ A/B<1 ∧ 2*A≠B ∧
        ∀ N : ℕ, 1≤N → ‖etaPaired N (ratioPoint A B t)‖ ≤
          (Real.sqrt (A^2+B^2*t^2)/|A|)*((2*N+1:ℕ):ℝ)^(-(A/B)) := by
  constructor
  · rintro ⟨hb,hp,hu,hd,hz⟩
    refine ⟨hb,hp,hu,hd,fun N hN => ?_⟩
    rw [←ratioPoint_etaBudget_exact hp hb N]
    exact (zeta_zero_iff_all_eta_tests hp hu).mp hz N hN
  · rintro ⟨hb,hp,hu,hd,htests⟩
    refine ⟨hb,hp,hu,hd,(zeta_zero_iff_all_eta_tests hp hu).mpr (fun N hN => ?_)⟩
    rw [ratioPoint_etaBudget_exact hp hb N]
    exact htests N hN

#print axioms ratioPoint_norm_exact
#print axioms ratioPoint_etaBudget_exact
#print axioms ratioOffLine_iff_eta_tests
end ATK.ForaDaLinha

namespace ATK.ForaDaLinha
open ATK.BLEulerMaclaurin Filter Topology

/-- Two continuous components of the genuine eta numerator. The energy
criterion leaves the real ratio unknown and preserves the signed finite tail. -/
theorem ratioOffLine_iff_energy {A B t : ℝ} :
    RatioOffLine A B t ↔
      B≠0 ∧ 0<A/B ∧ A/B<1 ∧ 2*A≠B ∧
      Tendsto (fun N => etaEnergy N (ratioPoint A B t)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hb,hp,hu,hd,hz⟩
    exact ⟨hb,hp,hu,hd,(zeta_zero_iff_energy_limit_zero hp hu).mp hz⟩
  · rintro ⟨hb,hp,hu,hd,hz⟩
    exact ⟨hb,hp,hu,hd,(zeta_zero_iff_energy_limit_zero hp hu).mpr hz⟩

theorem not_RH_iff_ratio_energy :
    ¬RiemannHypothesis ↔ ∃ A B t : ℝ,
      B≠0 ∧ 0<A/B ∧ A/B<1 ∧ 2*A≠B ∧
      Tendsto (fun N => etaEnergy N (ratioPoint A B t)) atTop (𝓝 0) := by
  rw [not_RH_iff_ratioOffLine]
  exact ⟨fun ⟨A,B,t,h⟩ => ⟨A,B,t,ratioOffLine_iff_energy.mp h⟩,
    fun ⟨A,B,t,h⟩ => ⟨A,B,t,ratioOffLine_iff_energy.mpr h⟩⟩

#print axioms ratioOffLine_iff_energy
#print axioms not_RH_iff_ratio_energy
end ATK.ForaDaLinha
