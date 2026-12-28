import ATK.CalorFaixaOp
import ATK.FaixaDeBruijn

/-!
# ATK — O fluxo do calor encolhe a faixa dos zeros (de Bruijn 1950, caso polinomial)

**`faixa_calorExato`**: se `p ∈ ℝ[X]`, `p ≠ 0`, tem todas as raízes complexas com `(Im r)² ≤ B` e `λ ≥ 0`,
então todas as raízes de `e^{−λD²}p` (`ATK.PolyaCalor.calorExato`) têm `(Im w)² ≤ máx(B − 2λ, 0)`.

Prova: `cos(aD)` com `a² = 2λ/n` (`op`) satisfaz `P(z + ia) + P(z − ia) = 2·(cos(aD)P)(z)` (Taylor,
`media_eq`), logo cada passo tira `a²` de `(Im)²` (`ATK.FaixaDeBruijn.faixa_media`); `n` passos tiram `2λ`;
`cos(aD)^n p → e^{−λD²}p` coeficiente a coeficiente (`tendsto_iter_op`), e a cota passa ao limite
(Hurwitz para polinômios, `faixa_de_tendsto`). Com `B = 0` reencontra Pólya (`realRooted_calorExato`).
-/

open Polynomial Filter Topology Finset Complex

namespace ATK.CalorFaixa

/-! ## 1. Grau e coeficiente líder -/

theorem coeff_op_natDegree (s : ℝ) (J : ℕ) (q : ℝ[X]) :
    (op s J q).coeff q.natDegree = q.coeff q.natDegree := by
  rw [op, finset_sum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [coeff_smul, coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt (by omega), smul_zero,
      smul_zero]
  · intro h; simp at h

theorem natDegree_op_le (s : ℝ) (J : ℕ) (q : ℝ[X]) : (op s J q).natDegree ≤ q.natDegree := by
  rw [op]
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_smul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _))

theorem op_ne_zero (s : ℝ) (J : ℕ) {q : ℝ[X]} (hq : q ≠ 0) : op s J q ≠ 0 := by
  intro h
  have := coeff_op_natDegree s J q
  rw [h, coeff_zero] at this
  exact leadingCoeff_ne_zero.mpr hq this.symm

theorem natDegree_op (s : ℝ) (J : ℕ) {q : ℝ[X]} (hq : q ≠ 0) : (op s J q).natDegree = q.natDegree :=
  le_antisymm (natDegree_op_le s J q) (le_natDegree_of_ne_zero (by
    rw [coeff_op_natDegree]; exact leadingCoeff_ne_zero.mpr hq))

theorem iter_spec (s : ℝ) (J : ℕ) {q : ℝ[X]} (hq : q ≠ 0) (n : ℕ) :
    (op s J)^[n] q ≠ 0 ∧ ((op s J)^[n] q).natDegree = q.natDegree ∧
      ((op s J)^[n] q).coeff q.natDegree = q.coeff q.natDegree := by
  induction n with
  | zero => exact ⟨hq, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h0, hd, hc⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨op_ne_zero s J h0, by rw [natDegree_op s J h0, hd], ?_⟩
    have := coeff_op_natDegree s J ((op s J)^[n] q)
    rw [hd] at this
    rw [this, hc]

/-! ## 2. `P(z + ia) + P(z − ia) = 2·(cos(aD)P)(z)` -/

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (J : ℕ) :
    ∑ k ∈ range (2 * J), f k = ∑ j ∈ range J, (f (2 * j) + f (2 * j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      add_assoc]

theorem hasse_eval (Q : ℂ[X]) (k : ℕ) (z : ℂ) :
    (hasseDeriv k Q).eval z = (derivative^[k] Q).eval z / (k.factorial : ℂ) := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := k)) Q
  rw [LinearMap.smul_apply] at h
  rw [← h, eval_smul, nsmul_eq_mul]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

theorem media_eq (s : ℝ) (J : ℕ) (q : ℝ[X]) (z : ℂ) (a : ℝ) (ha : a ^ 2 = s)
    (hd : q.natDegree < 2 * (J + 1)) :
    (q.map (algebraMap ℝ ℂ)).eval (z + a * I) + (q.map (algebraMap ℝ ℂ)).eval (z - a * I) =
      2 * ((op s J q).map (algebraMap ℝ ℂ)).eval z := by
  set Q := q.map (algebraMap ℝ ℂ)
  have hQd : Q.natDegree < 2 * (J + 1) := by rw [natDegree_map]; exact hd
  have tay : ∀ c : ℂ, Q.eval (z + c) = ∑ k ∈ range (2 * (J + 1)), (hasseDeriv k Q).eval z * c ^ k := by
    intro c
    rw [add_comm z c, ← taylor_eval, eval_eq_sum_range' (by rwa [natDegree_taylor])]
    simp only [taylor_coeff]
  rw [sub_eq_add_neg, tay, tay, ← Finset.sum_add_distrib, sum_range_two_mul, op, Polynomial.map_sum,
    eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc2 : ((a : ℂ) * I) ^ 2 = ((-s : ℝ) : ℂ) := by
    rw [mul_pow, I_sq, ← ha]; push_cast; ring
  have heven : ((a : ℂ) * I) ^ (2 * j) = ((-s : ℝ) : ℂ) ^ j := by rw [pow_mul, hc2]
  have hodd : (-((a : ℂ) * I)) ^ (2 * j + 1) = -(((a : ℂ) * I) ^ (2 * j + 1)) :=
    Odd.neg_pow ⟨j, rfl⟩ _
  have hev2 : (-((a : ℂ) * I)) ^ (2 * j) = ((a : ℂ) * I) ^ (2 * j) := Even.neg_pow ⟨j, by ring⟩ _
  rw [hodd, hev2, heven, Polynomial.map_smul, eval_smul, hasse_eval, iterate_derivative_map, smul_eq_mul]
  simp only [map_div₀, map_pow, map_neg, Complex.coe_algebraMap, map_natCast, ofReal_neg]
  ring

/-! ## 3. Coeficientes reais -/

theorem eval_map_conj (q : ℝ[X]) (z : ℂ) :
    (q.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ ((q.map (algebraMap ℝ ℂ)).eval z) := by
  rw [eval_map, eval_map, hom_eval₂]
  congr 1
  exact RingHom.ext fun r => (Complex.conj_ofReal r).symm

/-! ## 4. Um passo e `n` passos -/

theorem map_ne_zero' {q : ℝ[X]} (hq : q ≠ 0) : q.map (algebraMap ℝ ℂ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq

theorem raizes_op {q : ℝ[X]} (hq : q ≠ 0) {J : ℕ} (hd : q.natDegree < 2 * (J + 1)) {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hr : ∀ r ∈ (q.map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B) :
    ∀ w ∈ ((op s J q).map (algebraMap ℝ ℂ)).roots, w.im ^ 2 ≤ max (B - s) 0 := by
  intro w hw
  have hw0 : ((op s J q).map (algebraMap ℝ ℂ)).eval w = 0 :=
    (mem_roots (map_ne_zero' (op_ne_zero s J hq))).mp hw
  have hm := media_eq s J q w (Real.sqrt s) (Real.sq_sqrt hs.le) hd
  rw [hw0, mul_zero] at hm
  rcases ATK.FaixaDeBruijn.faixa_media (map_ne_zero' hq) (eval_map_conj q) (Real.sqrt_pos.mpr hs)
      (Δ := Real.sqrt B) (fun r hr' => by rw [Real.sq_sqrt hB]; exact hr r hr') hm with h | h
  · rw [h]; simp
  · rw [Real.sq_sqrt hs.le, Real.sq_sqrt hB] at h
    exact le_max_of_le_left (by linarith)

theorem raizes_iter {q : ℝ[X]} (hq : q ≠ 0) {J : ℕ} (hd : q.natDegree < 2 * (J + 1)) {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hr : ∀ r ∈ (q.map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B) (n : ℕ) :
    ∀ w ∈ (((op s J)^[n] q).map (algebraMap ℝ ℂ)).roots, w.im ^ 2 ≤ max (B - n * s) 0 := by
  induction n with
  | zero => intro w hw; simpa [max_eq_left hB] using hr w hw
  | succ n ih =>
    obtain ⟨h0, hdn, -⟩ := iter_spec s J hq n
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    have := raizes_op h0 (by rw [hdn]; exact hd) hs (le_max_right _ _) ih w hw
    refine this.trans ?_
    push_cast
    rcases le_total 0 (B - n * s) with h | h
    · rw [max_eq_left h]; apply max_le_max_right; linarith
    · rw [max_eq_right h, max_eq_right (by linarith : (0:ℝ) - s ≤ 0)]; exact le_max_right _ _

/-! ## 5. Hurwitz para polinômios, com faixa -/

theorem prod_norm_ge (w : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (s : Multiset ℂ) (h : ∀ r ∈ s, δ ≤ ‖w - r‖) :
    δ ^ Multiset.card s ≤ ‖(s.map fun r => w - r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h r (Multiset.mem_cons_self r s))
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq)) (by positivity) (norm_nonneg _)

theorem norm_eval_ge_faixa {q : ℝ[X]} (hq : q ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ r ∈ (q.map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B) (w : ℂ) (hw : Real.sqrt B ≤ |w.im|) :
    |q.leadingCoeff| * (|w.im| - Real.sqrt B) ^ q.natDegree ≤ ‖(q.map (algebraMap ℝ ℂ)).eval w‖ := by
  set P := q.map (algebraMap ℝ ℂ)
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hev : P.eval w = P.leadingCoeff * (P.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 1; congr 1
    apply Multiset.map_congr rfl
    intro r _; simp
  have hlc : P.leadingCoeff = (q.leadingCoeff : ℂ) := by
    rw [leadingCoeff_map]; rfl
  have hdeg : P.natDegree = q.natDegree := natDegree_map _
  rw [hev, norm_mul, hlc, Complex.norm_real, Real.norm_eq_abs, ← hdeg, ← hcard]
  refine mul_le_mul_of_nonneg_left (prod_norm_ge w (by linarith) _ fun r hr' => ?_) (abs_nonneg _)
  have h1 := Complex.abs_im_le_norm (w - r)
  rw [sub_im] at h1
  have h2 : |r.im| ≤ Real.sqrt B := Real.abs_le_sqrt (hr r hr')
  have h3 := abs_sub_abs_le_abs_sub w.im r.im
  linarith

theorem eval_map_eq_sum {q : ℝ[X]} {d : ℕ} (hq : q.natDegree ≤ d) (w : ℂ) :
    (q.map (algebraMap ℝ ℂ)).eval w = ∑ i ∈ range (d + 1), (q.coeff i : ℂ) * w ^ i := by
  rw [eval_eq_sum_range' (n := d + 1) (lt_of_le_of_lt natDegree_map_le (by omega))]
  simp only [coeff_map]; rfl

theorem faixa_de_tendsto {f : ℕ → ℝ[X]} {g : ℝ[X]} {d : ℕ} (hf0 : ∀ N, f N ≠ 0)
    (hdeg : ∀ N, (f N).natDegree = d) (hlim : ∀ k, Tendsto (fun N => (f N).coeff k) atTop (𝓝 (g.coeff k)))
    (hg : g.coeff d ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ N, ∀ r ∈ ((f N).map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B) :
    ∀ w ∈ (g.map (algebraMap ℝ ℂ)).roots, w.im ^ 2 ≤ B := by
  intro w hw
  by_contra hc
  rw [not_le] at hc
  have hsq : Real.sqrt B < |w.im| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hB hc
  set δ := |w.im| - Real.sqrt B
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hgd : g.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have := hlim k
    have h0 : ∀ N, (f N).coeff k = 0 := fun N => coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact_mod_cast hk)
    simp only [h0] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  have hg0 : g ≠ 0 := fun h => hg (by rw [h, coeff_zero])
  have hw0 : (g.map (algebraMap ℝ ℂ)).eval w = 0 := (mem_roots (map_ne_zero' hg0)).mp hw
  have hlow : ∀ N, |(f N).coeff d| * δ ^ d ≤ ‖((f N).map (algebraMap ℝ ℂ)).eval w‖ := by
    intro N
    have := norm_eval_ge_faixa (hf0 N) hB (hr N) w hsq.le
    rwa [hdeg, leadingCoeff, hdeg] at this
  have hT1 : Tendsto (fun N => |(f N).coeff d| * δ ^ d) atTop (𝓝 (|g.coeff d| * δ ^ d)) :=
    ((hlim d).abs).mul_const _
  have hT2 : Tendsto (fun N => ‖((f N).map (algebraMap ℝ ℂ)).eval w‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun N => ∑ i ∈ range (d + 1), ((f N).coeff i : ℂ) * w ^ i) atTop
        (𝓝 (∑ i ∈ range (d + 1), (g.coeff i : ℂ) * w ^ i)) :=
      tendsto_finset_sum _ fun i _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (hlim i)).mul_const _
    rw [← eval_map_eq_sum hgd, hw0] at hs
    have := hs.norm
    rw [norm_zero] at this
    refine this.congr' (Eventually.of_forall fun N => ?_)
    show _ = ‖_‖
    rw [eval_map_eq_sum (hdeg N).le]
  have hle := le_of_tendsto_of_tendsto' hT1 hT2 hlow
  have : 0 < |g.coeff d| * δ ^ d := by
    have := abs_pos.mpr hg; positivity
  linarith

/-! ## 6. O teorema -/

/-- **de Bruijn (caso polinomial)**: `e^{−λD²}` tira `2λ` de `(Im)²` das raízes. -/
theorem faixa_calorExato {p : ℝ[X]} (hp : p ≠ 0) {B l : ℝ} (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hr : ∀ r ∈ (p.map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B) :
    ∀ w ∈ ((ATK.PolyaCalor.calorExato l p).map (algebraMap ℝ ℂ)).roots,
      w.im ^ 2 ≤ max (B - 2 * l) 0 := by
  rcases hl.eq_or_lt with rfl | hl'
  · rw [ATK.PolyaCalor.calorExato_zero]
    intro w hw; simpa [max_eq_left hB] using hr w hw
  set J := p.natDegree + 1
  have hd : p.natDegree < 2 * (J + 1) := by omega
  set f : ℕ → ℝ[X] := fun N => (op (2 * l / ((N + 1 : ℕ) : ℝ)) J)^[N + 1] p
  have hlim : ∀ k, Tendsto (fun N => (f N).coeff k) atTop
      (𝓝 ((ATK.PolyaCalor.calorExato l p).coeff k)) := fun k =>
    (tendsto_iter_op l J (by omega) p k).comp (tendsto_add_atTop_nat 1)
  have hsN : ∀ N : ℕ, 0 < 2 * l / ((N + 1 : ℕ) : ℝ) := fun N => by positivity
  have hspec := fun N => iter_spec (2 * l / ((N + 1 : ℕ) : ℝ)) J hp (N + 1)
  have hg : (ATK.PolyaCalor.calorExato l p).coeff p.natDegree ≠ 0 := by
    have h := hlim p.natDegree
    have hc : ∀ N, (f N).coeff p.natDegree = p.coeff p.natDegree := fun N => (hspec N).2.2
    simp only [hc] at h
    rw [← tendsto_nhds_unique tendsto_const_nhds h]
    exact leadingCoeff_ne_zero.mpr hp
  refine faixa_de_tendsto (f := f) (d := p.natDegree) (fun N => (hspec N).1) (fun N => (hspec N).2.1)
    hlim hg (le_max_right _ _) (fun N r hr' => ?_)
  have := raizes_iter hp hd (hsN N) hB hr (N + 1) r hr'
  have e : B - ((N + 1 : ℕ) : ℝ) * (2 * l / ((N + 1 : ℕ) : ℝ)) = B - 2 * l := by
    have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rwa [e] at this

end ATK.CalorFaixa

#print axioms ATK.CalorFaixa.media_eq
#print axioms ATK.CalorFaixa.faixa_de_tendsto
#print axioms ATK.CalorFaixa.faixa_calorExato
