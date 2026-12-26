import ATK.CalorCosh
import ATK.CalorFaixa

/-!
# ATK — N6 (de Bruijn) a partir de uma única folha: aproximantes polinomiais de `H₀`

**`faixa_H_de_aproximantes`**: se existem polinômios reais `p_N ≠ 0`, com todas as raízes em `(Im)² ≤ 1/4`, tais que
`p_N → c·H₀` (`c ≠ 0`) uniformemente em todo disco, então, para todo `t > 0`, os zeros de `H_t` satisfazem
`(Im z)² ≤ máx(1/4 − 2t, 0)`; em particular **`1/8 ∈ S`** (`S_nonempty_de_aproximantes`, N6 na escala do ATK;
`1/2` na escala padrão, `ATK.TransporteDBN`).

Composição: polinômio → `cos(aD)^n` (faixa encolhe `n a²`, `ATK.CalorFaixa.raizes_iter` + `media_eq`) →
Hurwitz em `N` (`p_N → c·H₀` ⇒ `cos(aD)^n p_N → c·G n a`) → Hurwitz em `n` (`G n √(2t/n) → H_t`,
`ATK.CalorCosh.tendstoUniformlyOn_G`). A folha que resta é a fatoração par de Hadamard de `ξ`
(`ATK.ZeroClasses.Hadamard` dá `ξ = e^{A+Bs}·P`); os zeros de `H₀ = gXi/2` têm `|Im| < 1/2`.
-/

open Complex Filter Topology Metric Set MeasureTheory Polynomial

namespace ATK.N6Montagem

open ATK.DBN ATK.DBNF ATK.CalorCosh ATK.CalorFaixa ATK.Hurwitz
open ATK.XiPhi (Phi)

/-- O passo `cos(aD)` em funções: `F ↦ (F(· + ia) + F(· − ia))/2`. -/
noncomputable def Mfun (a : ℝ) (F : ℂ → ℂ) : ℂ → ℂ := fun z => (F (z + a * I) + F (z - a * I)) / 2

theorem G_eq_iter {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : G n a = (Mfun a)^[n] (H 0) := by
  induction n with
  | zero => funext z; exact G_zero a z
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext z; exact G_succ n ha z

theorem Mfun_smul (a : ℝ) (c : ℂ) (F : ℂ → ℂ) : Mfun a (fun z => c * F z) = fun z => c * Mfun a F z := by
  funext z; simp only [Mfun]; ring

theorem iter_Mfun_smul (a : ℝ) (c : ℂ) (F : ℂ → ℂ) (n : ℕ) :
    (Mfun a)^[n] (fun z => c * F z) = fun z => c * (Mfun a)^[n] F z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Mfun_smul]

theorem Mfun_differentiable (a : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (Mfun a F) := by
  unfold Mfun
  exact ((hF.comp (differentiable_id.add_const _)).add (hF.comp (differentiable_id.sub_const _))).div_const 2

theorem iter_Mfun_differentiable (a : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ) :
    Differentiable ℂ ((Mfun a)^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [Function.iterate_succ_apply']; exact Mfun_differentiable a ih

theorem Mfun_tendsto {a : ℝ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ z0 r, TendstoUniformlyOn F g atTop (closedBall z0 r)) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun N => Mfun a (F N)) (Mfun a g) atTop (closedBall z0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := (Metric.tendstoUniformlyOn_iff.mp (h (z0 + a * I) r)) ε hε
  have h2 := (Metric.tendstoUniformlyOn_iff.mp (h (z0 - a * I) r)) ε hε
  filter_upwards [h1, h2] with N hN1 hN2 z hz
  have hz1 : z + a * I ∈ closedBall (z0 + a * I) r := by
    rw [mem_closedBall, dist_add_right]; exact hz
  have hz2 : z - a * I ∈ closedBall (z0 - a * I) r := by
    rw [mem_closedBall, dist_sub_right]; exact hz
  have e1 := hN1 _ hz1
  have e2 := hN2 _ hz2
  simp only [Mfun, dist_eq_norm] at e1 e2 ⊢
  have : (g (z + a * I) + g (z - a * I)) / 2 - (F N (z + a * I) + F N (z - a * I)) / 2 =
      ((g (z + a * I) - F N (z + a * I)) + (g (z - a * I) - F N (z - a * I))) / 2 := by ring
  rw [this, norm_div, Complex.norm_two]
  have := norm_add_le (g (z + a * I) - F N (z + a * I)) (g (z - a * I) - F N (z - a * I))
  linarith

theorem iter_Mfun_tendsto {a : ℝ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ z0 r, TendstoUniformlyOn F g atTop (closedBall z0 r)) (n : ℕ) :
    ∀ z0 r, TendstoUniformlyOn (fun N => (Mfun a)^[n] (F N)) ((Mfun a)^[n] g) atTop (closedBall z0 r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro z0 r
    simp only [Function.iterate_succ_apply']
    exact Mfun_tendsto ih z0 r

/-- O passo em funções coincide com `op` em polinômios. -/
theorem iter_Mfun_poly (p : ℝ[X]) {J : ℕ} (hd : p.natDegree < 2 * (J + 1)) {a : ℝ} (n : ℕ) :
    (Mfun a)^[n] (fun z => (p.map (algebraMap ℝ ℂ)).eval z) =
      fun z => (((op (a ^ 2) J)^[n] p).map (algebraMap ℝ ℂ)).eval z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext z
    have hdn : ((op (a ^ 2) J)^[n] p).natDegree < 2 * (J + 1) := by
      have : ∀ m, ((op (a ^ 2) J)^[m] p).natDegree ≤ p.natDegree := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ihm => rw [Function.iterate_succ_apply']; exact (natDegree_op_le _ _ _).trans ihm
      exact lt_of_le_of_lt (this n) hd
    simp only [Mfun]
    rw [media_eq (a ^ 2) J _ z a rfl hdn]
    ring

/-- **Hurwitz com faixa fechada.** -/
theorem hurwitz_faixa {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ n, Differentiable ℂ (F n)) (hg : Differentiable ℂ g) {w0 : ℂ} (hw0 : g w0 ≠ 0)
    (hconv : ∀ z0 r, TendstoUniformlyOn F g atTop (closedBall z0 r))
    (hz : ∀ n z, F n z = 0 → z.im ^ 2 ≤ c) : ∀ z, g z = 0 → z.im ^ 2 ≤ c := by
  intro z0 hz0
  by_contra hc0
  rw [not_le] at hc0
  have han : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  rcases (han z0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z0) h
      (mem_univ w0)
    exact hw0 this
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, hne⟩ := h
    have hsq : Real.sqrt c < |z0.im| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hc hc0
    set δ := |z0.im| - Real.sqrt c
    have hδ : 0 < δ := by simp only [δ]; linarith
    set r := min (ε / 2) (δ / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hrδ : r ≤ δ / 2 := min_le_right _ _
    refine hurwitz_local hr (F := F) (fun n => (hF n).differentiableOn) hg.continuous.continuousOn
      (hconv z0 r) (fun n z hzb hz' => ?_) (fun z hzs => hne ?_ ?_) hz0
    · have h1 := hz n z hz'
      have h2 := Complex.abs_im_le_norm (z - z0)
      have h3 := mem_closedBall_iff_norm.mp hzb
      rw [Complex.sub_im] at h2
      have h4 := abs_sub_abs_le_abs_sub z0.im z.im
      rw [abs_sub_comm] at h4
      have h5 : Real.sqrt c < |z.im| := by linarith
      have h6 := Real.abs_le_sqrt h1
      linarith
    · rw [dist_eq_norm, mem_sphere_iff_norm.mp hzs]; exact hrε
    · intro h'
      rw [mem_singleton_iff] at h'
      rw [h', mem_sphere_iff_norm, sub_self, norm_zero] at hzs
      exact hr.ne' hzs.symm

theorem pesoC_pos (n : ℕ) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < pesoC n a u :=
  mul_pos (ATK.XiMom.Phi_pos hu) (pow_pos (Real.cosh_pos _) n)

theorem G_ne_zero_at_zero (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : G n a 0 ≠ 0 := by
  have hint : IntegrableOn (pesoC n a) (Ioi 0) := by
    refine Integrable.mono' (ATK.XiPhi.integrableOn_exp_neg_mul
      (160 * Real.exp (|(0 : ℝ)| + (n * a + 0) + (|(0 : ℝ)| + (n * a + 0)) ^ 2))) ?_ ?_
    · exact ((continuousOn_pesoC n a).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have := pesoC_cota (n := n) ha le_rfl (le_of_lt hu)
      rwa [zero_mul, Real.exp_zero, mul_one] at this
  have hG : G n a 0 = ((∫ u in Ioi (0 : ℝ), pesoC n a u : ℝ) : ℂ) := by
    rw [G, ← integral_complex_ofReal]
    congr 1; funext u; simp
  rw [hG, Complex.ofReal_ne_zero]
  apply ne_of_gt
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (pesoC n a) ∩ Ioi 0 :=
      fun u hu => ⟨(pesoC_pos n a (le_of_lt hu)).ne', hu⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (pesoC_pos n a (le_of_lt hu)).le

theorem G_differentiable (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : Differentiable ℂ (G n a) := by
  rw [G_eq_iter ha]; exact iter_Mfun_differentiable a (H_differentiable 0) n

/-- **A faixa de `H_t`, dados os aproximantes.** -/
theorem faixa_H_de_aproximantes (p : ℕ → ℝ[X]) (c : ℂ) (hc : c ≠ 0) (hp0 : ∀ N, p N ≠ 0)
    (hroots : ∀ N, ∀ r ∈ ((p N).map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ 1 / 4)
    (hconv : ∀ z0 r, TendstoUniformlyOn (fun N z => ((p N).map (algebraMap ℝ ℂ)).eval z)
      (fun z => c * H 0 z) atTop (closedBall z0 r))
    {t : ℝ} (ht : 0 < t) : ∀ z, H t z = 0 → z.im ^ 2 ≤ max (1 / 4 - 2 * t) 0 := by
  -- passo A: faixa de `G n a` para `n ≥ 1`
  have hA : ∀ n : ℕ, ∀ z, G (n + 1) (Real.sqrt (2 * t / ((n + 1 : ℕ) : ℝ))) z = 0 →
      z.im ^ 2 ≤ max (1 / 4 - 2 * t) 0 := by
    intro n
    set m := n + 1
    set a := Real.sqrt (2 * t / (m : ℝ))
    have hm : (0 : ℝ) < m := by positivity
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = 2 * t / m := Real.sq_sqrt (by positivity)
    set Fp : ℕ → ℂ → ℂ := fun N => (Mfun a)^[m] (fun z => ((p N).map (algebraMap ℝ ℂ)).eval z)
    have hlim : ∀ z0 r, TendstoUniformlyOn Fp (fun z => c * G m a z) atTop (closedBall z0 r) := by
      intro z0 r
      have := iter_Mfun_tendsto (a := a) hconv m z0 r
      rwa [iter_Mfun_smul, ← G_eq_iter ha.le] at this
    have hFp : ∀ N, Fp N = fun z => (((op (a ^ 2) ((p N).natDegree + 1))^[m] (p N)).map
        (algebraMap ℝ ℂ)).eval z := fun N => iter_Mfun_poly (p N) (by omega) m
    have hzF : ∀ N z, Fp N z = 0 → z.im ^ 2 ≤ max (1 / 4 - 2 * t) 0 := by
      intro N z hz
      rw [hFp N] at hz
      have hne := (iter_spec (a ^ 2) ((p N).natDegree + 1) (hp0 N) m).1
      have hmem : z ∈ (((op (a ^ 2) ((p N).natDegree + 1))^[m] (p N)).map (algebraMap ℝ ℂ)).roots :=
        (mem_roots (map_ne_zero' hne)).mpr hz
      have := raizes_iter (hp0 N) (by omega) (pow_pos ha 2) (by norm_num) (hroots N) m z hmem
      rwa [ha2, show (m : ℝ) * (2 * t / m) = 2 * t by field_simp] at this
    have hdiffF : ∀ N, Differentiable ℂ (Fp N) := fun N => by
      rw [hFp N]; exact Polynomial.differentiable _
    have hgd : Differentiable ℂ (fun z => c * G m a z) := (G_differentiable m ha.le).const_mul c
    have hg0 : c * G m a 0 ≠ 0 := mul_ne_zero hc (G_ne_zero_at_zero m ha.le)
    intro z hz
    exact hurwitz_faixa (le_max_right _ _) hdiffF hgd hg0 hlim hzF z (by simp [hz])
  -- passo B: `n → ∞`
  have hB : ∀ z0 r, TendstoUniformlyOn (fun n : ℕ => G (n + 1) (Real.sqrt (2 * t / ((n + 1 : ℕ) : ℝ))))
      (H t) atTop (closedBall z0 r) := by
    intro z0 r
    have h := tendstoUniformlyOn_G ht.le z0 r
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat 1).eventually (h ε hε)
  exact hurwitz_faixa (le_max_right _ _)
    (fun n => G_differentiable (n + 1) (Real.sqrt_nonneg _)) (H_differentiable t)
    (H_ne_zero_at_zero t) hB hA

/-- **N6 (de Bruijn), dados os aproximantes**: `1/8 ∈ S`. -/
theorem S_nonempty_de_aproximantes (p : ℕ → ℝ[X]) (c : ℂ) (hc : c ≠ 0) (hp0 : ∀ N, p N ≠ 0)
    (hroots : ∀ N, ∀ r ∈ ((p N).map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ 1 / 4)
    (hconv : ∀ z0 r, TendstoUniformlyOn (fun N z => ((p N).map (algebraMap ℝ ℂ)).eval z)
      (fun z => c * H 0 z) atTop (closedBall z0 r)) : (1 / 8 : ℝ) ∈ S := by
  intro z hz
  have h := faixa_H_de_aproximantes p c hc hp0 hroots hconv (by norm_num : (0 : ℝ) < 1 / 8) z hz
  rw [show (1 / 4 : ℝ) - 2 * (1 / 8) = 0 by norm_num, max_self] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))

end ATK.N6Montagem

#print axioms ATK.N6Montagem.hurwitz_faixa
#print axioms ATK.N6Montagem.faixa_H_de_aproximantes
#print axioms ATK.N6Montagem.S_nonempty_de_aproximantes
