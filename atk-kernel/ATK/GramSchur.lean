import ATK.GramBaezDuarte
import ATK.NecessidadeRH
import ATK.RelacionalDN
import ATK.BaezDuarteBridge
import ATK.RiemannConcrete

/-!
# Passo de Schur na distância de Báez-Duarte

Com `D_N = 1 − bᵀ G_N⁻¹ b` (`ATK.GramBaezDuarte.DN_eq_gram`), acrescentar `ρ_{N+1}` muda `D` por

`D_{N+1} − D_N = −u²/s`,  `s = a − vᵀG⁻¹v > 0`,  `u = β − vᵀG⁻¹b`,

com `v`, `a`, `β` a nova coluna de Gram, o novo termo diagonal e a nova entrada de `b`
(`DN_succ`). Daí a telescopia `D_N = D_1 − Σ_{k=1}^{N−1} u_k²/s_k` (`DN_telescopia`) e
`RH ⟺ Σ_k u_k²/s_k = D_1` (`rh_iff_soma_schur`): elo **equivalente** a RH, não mais fraco.
A parte de álgebra linear (`schur_quad`) vale para qualquer matriz simétrica invertível cujo bloco
principal é invertível.

Convenção: `D_N` é a distância em `L²(0, ∞)` do kernel, com `D_1 = 1 − (1−γ)²/(log 2π − γ)`
≈ 0,858212 (`ATK.GramExato.DN_um`). O valor 0,3142575 corresponde a `L²(0, 1)`
(`log 2π − γ − 1` no denominador), que não é a convenção do critério formalizado aqui.
-/

open Matrix Finset

namespace ATK.GramSchur

variable {N : ℕ}

/-- Componentes de `M *ᵥ Fin.snoc c d`. -/
theorem mulVec_snoc_castSucc (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : Fin N → ℝ) (d : ℝ)
    (k : Fin N) :
    (M *ᵥ Fin.snoc c d) k.castSucc =
      (M.submatrix Fin.castSucc Fin.castSucc *ᵥ c) k + M k.castSucc (Fin.last N) * d := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem mulVec_snoc_last (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : Fin N → ℝ) (d : ℝ) :
    (M *ᵥ Fin.snoc c d) (Fin.last N) =
      (fun j => M (Fin.last N) j.castSucc) ⬝ᵥ c + M (Fin.last N) (Fin.last N) * d := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem dot_snoc (y : Fin (N + 1) → ℝ) (c : Fin N → ℝ) (d : ℝ) :
    y ⬝ᵥ Fin.snoc c d = (fun j => y j.castSucc) ⬝ᵥ c + y (Fin.last N) * d := by
  simp [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Identidade de Schur** para `yᵀ M⁻¹ y`. -/
theorem schur_quad (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hsym : Mᵀ = M)
    (hM : IsUnit M.det) (hA : IsUnit (M.submatrix Fin.castSucc Fin.castSucc).det)
    (y : Fin (N + 1) → ℝ) :
    let A := M.submatrix Fin.castSucc Fin.castSucc
    let v : Fin N → ℝ := fun j => M j.castSucc (Fin.last N)
    let b : Fin N → ℝ := fun j => y j.castSucc
    let s := M (Fin.last N) (Fin.last N) - v ⬝ᵥ (A⁻¹ *ᵥ v)
    let u := y (Fin.last N) - v ⬝ᵥ (A⁻¹ *ᵥ b)
    s ≠ 0 ∧ y ⬝ᵥ (M⁻¹ *ᵥ y) = b ⬝ᵥ (A⁻¹ *ᵥ b) + u ^ 2 / s := by
  intro A v b s u
  have hrow : (fun j : Fin N => M (Fin.last N) j.castSucc) = v := by
    funext j
    have := congrFun (congrFun hsym (Fin.last N)) j.castSucc
    simpa [transpose_apply] using this.symm
  have hAsym : Aᵀ = A := by
    ext i j
    have := congrFun (congrFun hsym i.castSucc) j.castSucc
    simpa [A, transpose_apply] using this
  have hAA : ∀ c, A *ᵥ (A⁻¹ *ᵥ c) = c := fun c => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hAinvsym : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAsym]
  have hswap : b ⬝ᵥ (A⁻¹ *ᵥ v) = v ⬝ᵥ (A⁻¹ *ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAinvsym, dotProduct_comm]
  set w := A⁻¹ *ᵥ v
  set z := A⁻¹ *ᵥ b
  -- s ≠ 0
  have hs : s ≠ 0 := by
    intro hs0
    have hx : M *ᵥ Fin.snoc (-w) 1 = 0 := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [mulVec_snoc_last, hrow, Pi.zero_apply, dotProduct_neg]
        have : M (Fin.last N) (Fin.last N) - v ⬝ᵥ w = 0 := hs0
        linarith
      · rw [mulVec_snoc_castSucc, mulVec_neg, hAA, Pi.zero_apply]
        simp [v]
    have hx0 : (Fin.snoc (-w) (1 : ℝ) : Fin (N + 1) → ℝ) = 0 := by
      have := congrArg (fun x => M⁻¹ *ᵥ x) hx
      simpa [mulVec_mulVec, nonsing_inv_mul _ hM] using this
    have := congrFun hx0 (Fin.last N)
    simp [Fin.snoc_last] at this
  refine ⟨hs, ?_⟩
  set d := u / s
  have hsol : M *ᵥ Fin.snoc (z - d • w) d = y := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [mulVec_snoc_last, hrow, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have : d * s = u := div_mul_cancel₀ u hs
      simp only [s, u] at this
      linarith
    · rw [mulVec_snoc_castSucc, mulVec_sub, mulVec_smul, hAA, hAA]
      simp only [b, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hinv : M⁻¹ *ᵥ y = Fin.snoc (z - d • w) d := by
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  rw [hinv, dot_snoc, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change b ⬝ᵥ z - d * (b ⬝ᵥ w) + y (Fin.last N) * d = b ⬝ᵥ z + u ^ 2 / s
  rw [hswap]
  have hu : u = y (Fin.last N) - v ⬝ᵥ z := rfl
  have hd : d = u / s := rfl
  rw [hd]
  field_simp
  rw [hu]; ring

/-- O complemento de Schur é positivo quando `M` é definida positiva. -/
theorem schur_pos (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hsym : Mᵀ = M)
    (hpd : ATK.OmegaGramRho.PosDefQ M) (hA : IsUnit (M.submatrix Fin.castSucc Fin.castSucc).det) :
    0 < M (Fin.last N) (Fin.last N) - (fun j => M j.castSucc (Fin.last N)) ⬝ᵥ
      ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ fun j => M j.castSucc (Fin.last N)) := by
  set A := M.submatrix Fin.castSucc Fin.castSucc
  set v : Fin N → ℝ := fun j => M j.castSucc (Fin.last N)
  have hrow : (fun j : Fin N => M (Fin.last N) j.castSucc) = v := by
    funext j
    have := congrFun (congrFun hsym (Fin.last N)) j.castSucc
    simpa [transpose_apply] using this.symm
  have hAA : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  set w := A⁻¹ *ᵥ v
  set x : Fin (N + 1) → ℝ := Fin.snoc (-w) 1
  have hx0 : x ≠ 0 := by
    intro h; have := congrFun h (Fin.last N); simp [x, Fin.snoc_last] at this
  have hq := ATK.OmegaGramRho.quad_pos_of_posDef hpd hx0
  have hquad : ATK.OmegaGramRho.quad M x = x ⬝ᵥ (M *ᵥ x) := by
    simp only [ATK.OmegaGramRho.quad, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hMx : M *ᵥ x = Fin.snoc (0 : Fin N → ℝ) (M (Fin.last N) (Fin.last N) - v ⬝ᵥ w) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [mulVec_snoc_last, hrow, Fin.snoc_last, dotProduct_neg]; ring
    · rw [mulVec_snoc_castSucc, mulVec_neg, hAA, Fin.snoc_castSucc]
      simp [v]
  rw [hquad, hMx, dot_snoc] at hq
  simpa [x, Fin.snoc_last] using hq

/-! ## Aplicação à matriz de Gram de Báez-Duarte -/

open ATK.GramBaezDuarte (G b G_symm gram_posDef DN_eq_gram)

theorem G_sub (N : ℕ) : (G (N + 1)).submatrix Fin.castSucc Fin.castSucc = G N := rfl

theorem b_sub (N : ℕ) : (fun j : Fin N => b (N + 1) j.castSucc) = b N := rfl

theorem G_transpose (N : ℕ) : (G N)ᵀ = G N := by
  ext i j; exact G_symm N j i

theorem G_isUnit_det (N : ℕ) : IsUnit (G N).det :=
  (isUnit_iff_isUnit_det _).mp (ATK.OmegaGramRho.isUnit_of_posDef (gram_posDef N))

/-- Nova coluna de Gram. -/
noncomputable def vcol (N : ℕ) : Fin N → ℝ := fun j => G (N + 1) j.castSucc (Fin.last N)

/-- Complemento de Schur `s_N = a − vᵀ G_N⁻¹ v`. -/
noncomputable def sN (N : ℕ) : ℝ := G (N + 1) (Fin.last N) (Fin.last N) - vcol N ⬝ᵥ ((G N)⁻¹ *ᵥ vcol N)

/-- Inovação `u_N = β − vᵀ G_N⁻¹ b`. -/
noncomputable def uN (N : ℕ) : ℝ := b (N + 1) (Fin.last N) - vcol N ⬝ᵥ ((G N)⁻¹ *ᵥ b N)

theorem sN_pos (N : ℕ) : 0 < sN N := by
  have := schur_pos (G (N + 1)) (G_transpose _) (gram_posDef _) (by rw [G_sub]; exact G_isUnit_det N)
  rw [G_sub] at this
  exact this

/-- **Passo exato**: `D_{N+1} = D_N − u_N²/s_N`. -/
theorem DN_succ (N : ℕ) : ATK.Conditional.Riemann.DN (N + 1) =
    ATK.Conditional.Riemann.DN N - uN N ^ 2 / sN N := by
  have h := (schur_quad (G (N + 1)) (G_transpose _) (G_isUnit_det _)
    (by rw [G_sub]; exact G_isUnit_det N) (b (N + 1))).2
  simp only [G_sub, b_sub] at h
  rw [DN_eq_gram, DN_eq_gram, h]
  unfold uN sN vcol
  ring

/-- **Telescopia**: `D_N = D_1 − Σ_{k=1}^{N−1} u_k²/s_k`. -/
theorem DN_telescopia : ∀ N : ℕ, 1 ≤ N → ATK.Conditional.Riemann.DN N =
    ATK.Conditional.Riemann.DN 1 - ∑ k ∈ Finset.Ico 1 N, uN k ^ 2 / sN k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [DN_succ, ih, Finset.sum_Ico_succ_top hN]; ring

/-- **Elo equivalente**: `RH ⟺ Σ_k u_k²/s_k → D_1`. -/
theorem rh_iff_soma_schur : RiemannHypothesis ↔
    Filter.Tendsto (fun N => ∑ k ∈ Finset.Ico 1 N, uN k ^ 2 / sN k) Filter.atTop
      (nhds (ATK.Conditional.Riemann.DN 1)) := by
  rw [ATK.NecessidadeRH.rh_iff_DN]
  have hev : (fun N => ∑ k ∈ Finset.Ico 1 N, uN k ^ 2 / sN k) =ᶠ[Filter.atTop]
      fun N => ATK.Conditional.Riemann.DN 1 - ATK.Conditional.Riemann.DN N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [DN_telescopia N hN]; ring
  rw [Filter.tendsto_congr' hev]
  constructor
  · intro h; simpa using tendsto_const_nhds.sub h
  · intro h
    have := tendsto_const_nhds (x := ATK.Conditional.Riemann.DN 1) |>.sub h
    simpa using this

/-! ## Perda relativa -/

open ATK.Conditional.Riemann (DN DN_nonneg)

/-- **Perda relativa exata**: `1 − D_{N+1}/D_N = u_N²/(s_N D_N)`. -/
theorem perda_relativa (N : ℕ) : 1 - DN (N + 1) / DN N = uN N ^ 2 / (sN N * DN N) := by
  have hD := ATK.RelacionalDN.DN_pos N
  have hs := sN_pos N
  rw [DN_succ]; field_simp; ring

/-- **Minorante por blocos ⇒ RH** (elo suficiente): se ao longo de índices `K j` vale
`D_{K(j+1)} ≤ (1 − a_j) D_{K j}` e `Σ a_j = ∞`, então RH (nem `K → ∞` nem `a_j ≥ 0` são precisos). -/
theorem rh_de_minorante_blocos (K : ℕ → ℕ)
    (a : ℕ → ℝ) (hmin : ∀ j, DN (K (j + 1)) ≤ (1 - a j) * DN (K j))
    (hdiv : Filter.Tendsto (fun J => ∑ j ∈ Finset.range J, a j) Filter.atTop Filter.atTop) :
    RiemannHypothesis := by
  have hprod : ∀ J, DN (K J) ≤ DN (K 0) * Real.exp (-∑ j ∈ Finset.range J, a j) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, neg_add, Real.exp_add]
      have h1 : 1 - a J ≤ Real.exp (-a J) := by linarith [Real.add_one_le_exp (-a J)]
      calc DN (K (J + 1)) ≤ (1 - a J) * DN (K J) := hmin J
        _ ≤ Real.exp (-a J) * DN (K J) := mul_le_mul_of_nonneg_right h1 (DN_nonneg _)
        _ ≤ Real.exp (-a J) * (DN (K 0) * Real.exp (-∑ j ∈ Finset.range J, a j)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by ring
  have hlim : Filter.Tendsto (fun J => DN (K 0) * Real.exp (-∑ j ∈ Finset.range J, a j))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul (DN (K 0))
  have hinf : ⨅ N, DN N = 0 := by
    have hb : BddBelow (Set.range DN) := ⟨0, by rintro _ ⟨n, rfl⟩; exact DN_nonneg n⟩
    refine le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall fun J =>
      (ciInf_le hb (K J)).trans (hprod J))) (le_ciInf DN_nonneg)
  exact ATK.BaezDuarteBridge.riemann_of_iInf_zero hinf

/-! ## Ordem logarítmica discreta -/

/-- Telescopia logarítmica: `Σ_{n=1}^{N−1} log(D_n/D_{n+1}) = log(D_1/D_N)`. -/
theorem log_telescopia : ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Ico 1 N, Real.log (DN n / DN (n + 1)) = Real.log (DN 1 / DN N) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 := ATK.RelacionalDN.DN_pos 1
    have hN' := ATK.RelacionalDN.DN_pos N
    have hN1 := ATK.RelacionalDN.DN_pos (N + 1)
    rw [Finset.sum_Ico_succ_top hN, ih, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp

/-- **RH ⟺ a soma das perdas logarítmicas diverge** (elo equivalente; a ordem discreta
`Λ_n = log(D_n/D_{n+1})/log((n+1)/n)` é esta perda dividida por `log((n+1)/n)`). -/
theorem rh_iff_log_diverge : RiemannHypothesis ↔ Filter.Tendsto
    (fun N => ∑ n ∈ Finset.Ico 1 N, Real.log (DN n / DN (n + 1))) Filter.atTop Filter.atTop := by
  rw [ATK.NecessidadeRH.rh_iff_DN]
  have hev : (fun N => ∑ n ∈ Finset.Ico 1 N, Real.log (DN n / DN (n + 1))) =ᶠ[Filter.atTop]
      fun N => Real.log (DN 1) - Real.log (DN N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [log_telescopia N hN, Real.log_div (ATK.RelacionalDN.DN_pos 1).ne'
      (ATK.RelacionalDN.DN_pos N).ne']
  rw [Filter.tendsto_congr' hev]
  constructor
  · intro h
    have hl : Filter.Tendsto (fun N => Real.log (DN N)) Filter.atTop Filter.atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨h, Filter.Eventually.of_forall fun N => ATK.RelacionalDN.DN_pos N⟩)
    have := (Filter.tendsto_neg_atBot_atTop.comp hl).atTop_add
      (tendsto_const_nhds (x := Real.log (DN 1)))
    exact this.congr fun N => by simp only [Function.comp]; ring
  · intro h
    have hl : Filter.Tendsto (fun N => Real.log (DN N)) Filter.atTop Filter.atBot := by
      have := (Filter.tendsto_atTop_add_const_left _ (-Real.log (DN 1)) h)
      refine Filter.tendsto_neg_atTop_atBot.comp this |>.congr fun N => ?_
      simp
    have he := Real.tendsto_exp_atBot.comp hl
    refine he.congr fun N => ?_
    simp [Function.comp, Real.exp_log (ATK.RelacionalDN.DN_pos N)]

/-- Cota inferior de energia normalizada implica contração de um bloco,
    sem divisão pela distância residual. -/
theorem block_contraction_of_energy (m n : ℕ) (a : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : a * DN m ≤
      (∑ k ∈ Finset.Ico 1 n, uN k ^ 2 / sN k) -
      (∑ k ∈ Finset.Ico 1 m, uN k ^ 2 / sN k)) :
    DN n ≤ (1 - a) * DN m := by
  have h₁ := DN_telescopia m hm
  have h₂ := DN_telescopia n hn
  change DN m = DN 1 - _ at h₁
  change DN n = DN 1 - _ at h₂
  nlinarith only [h, h₁, h₂]

/-- Composição da energia acumulada com o critério de contração por blocos. -/
theorem rh_of_block_energy (K : ℕ → ℕ) (a : ℕ → ℝ)
    (hK : ∀ j, 1 ≤ K j)
    (henergy : ∀ j, a j * DN (K j) ≤
      (∑ k ∈ Finset.Ico 1 (K (j + 1)), uN k ^ 2 / sN k) -
      (∑ k ∈ Finset.Ico 1 (K j), uN k ^ 2 / sN k))
    (hdiv : Filter.Tendsto (fun J => ∑ j ∈ Finset.range J, a j)
      Filter.atTop Filter.atTop) : RiemannHypothesis := by
  have hmin : ∀ j, DN (K (j + 1)) ≤ (1 - a j) * DN (K j) := by
    intro j
    exact block_contraction_of_energy (K j) (K (j + 1)) (a j)
      (hK j) (hK (j + 1)) (henergy j)
  exact rh_de_minorante_blocos K a hmin hdiv

end ATK.GramSchur

#print axioms ATK.GramSchur.schur_quad
#print axioms ATK.GramSchur.schur_pos
#print axioms ATK.GramSchur.sN_pos
#print axioms ATK.GramSchur.DN_succ
#print axioms ATK.GramSchur.DN_telescopia
#print axioms ATK.GramSchur.rh_iff_soma_schur
#print axioms ATK.GramSchur.perda_relativa
#print axioms ATK.GramSchur.rh_de_minorante_blocos
#print axioms ATK.GramSchur.log_telescopia
#print axioms ATK.GramSchur.rh_iff_log_diverge

namespace ATK.GramSchur
open ATK.Conditional.Riemann (DN)

theorem exactCompression_eq_schur (n : ℕ) :
    ATK.RiemannConcrete.exactCompression n = uN n ^ 2 / (sN n * DN n) := by
  rw [ATK.RiemannConcrete.exactCompression, if_neg (ATK.RelacionalDN.DN_pos n).ne']
  exact perda_relativa n

theorem schur_normalized_bounds (n : ℕ) :
    0 ≤ uN n ^ 2 / (sN n * DN n) ∧
    uN n ^ 2 / (sN n * DN n) ≤ 1 := by
  rw [← exactCompression_eq_schur]
  exact ATK.RiemannConcrete.exactCompression_bounds n

theorem schur_budget (N : ℕ) :
    DN N ≤ DN 0 / (1 + ∑ n ∈ Finset.range N, uN n ^ 2 / (sN n * DN n)) := by
  simp_rw [← exactCompression_eq_schur]
  exact ATK.RiemannConcrete.exactCompression_budget N

theorem rh_of_schur_unbounded
    (h : ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ n ∈ Finset.range N, uN n ^ 2 / (sN n * DN n)) :
    RiemannHypothesis := by
  apply ATK.BaezDuarteBridge.riemann_of_iInf_zero
  apply ATK.RiemannConcrete.compression_to_terminal_residual
  intro B
  obtain ⟨N, hN⟩ := h B
  exact ⟨N, by simpa only [← exactCompression_eq_schur] using hN⟩

#print axioms exactCompression_eq_schur
#print axioms schur_normalized_bounds
#print axioms schur_budget
#print axioms rh_of_schur_unbounded
end ATK.GramSchur

/-! ## Fronteira finita quantitativa e zero variacional orientado

A célula recíproca factorial e a cauda real partilham o mesmo coeficiente S.
O piso é válido para todo vetor, não supõe RH e não é uniforme em N.
-/
namespace ATK.GramSchur
open MeasureTheory Set Filter Topology
open ATK.Conditional.Riemann
open ATK.BaezDuarteBridge

noncomputable def factorialFloor (N : ℕ) : ℝ :=
  (1 / (N.factorial : ℝ) - 1 / ((N.factorial : ℝ) + 1)) / 4

theorem factorialFloor_pos (N : ℕ) : 0 < factorialFloor N := by
  have h : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  unfold factorialFloor
  have h' := one_div_lt_one_div_of_lt h (show (N.factorial : ℝ) < (N.factorial : ℝ) + 1 by linarith)
  linarith

theorem factorialFloor_le_quarter (N : ℕ) : factorialFloor N ≤ 1 / 4 := by
  have h : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h' : (1 : ℝ) / N.factorial ≤ 1 := (div_le_one (by positivity)).mpr h
  have hp : 0 ≤ (1 : ℝ) / ((N.factorial : ℝ) + 1) := by positivity
  unfold factorialFloor
  linarith

theorem factorial_cell_residual {N : ℕ} (c : Fin N → ℝ) {t : ℝ}
    (ht : t ∈ ATK.OmegaGramL2.step N.factorial) :
    res c t = 1 - tailS c * Int.fract (1 / t) := by
  have hL : 1 ≤ N.factorial := Nat.factorial_pos N
  have hF : ATK.GramBaezDuarte.F c t = ATK.GramBaezDuarte.S c * Int.fract (1 / t) := by
    rw [ATK.GramBaezDuarte.F_decomp]
    have hz : (∑ k : Fin N, c k * ATK.RhoIndependente.rho (K := ℝ) (k.val + 1) t) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ATK.RelacionalDN.nb_rho_zero_of_dvd (Nat.succ_pos _)
        (Nat.dvd_factorial (Nat.succ_pos _) k.isLt) hL ht, mul_zero]
    rw [hz, zero_add]
  change chi t - ATK.GramBaezDuarte.F c t = _
  rw [hF, ATK.RiemannFaithful.chi_of_mem (ATK.OmegaGramL2.step_subset _ hL ht)]
  rfl

theorem factorialFloor_le_residualSq {N : ℕ} (c : Fin N → ℝ) :
    factorialFloor N ≤ residualSq N c := by
  by_cases hS : (1 / 4 : ℝ) ≤ tailS c ^ 2
  · exact (factorialFloor_le_quarter N).trans (hS.trans (tailS_sq_le c))
  · have hs : tailS c < 1 / 2 := by
      by_contra! hh
      have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ tailS c + 1 / 2 by linarith)
      nlinarith
    have hpt : ∀ t ∈ ATK.OmegaGramL2.step N.factorial, (1 / 4 : ℝ) ≤ res c t ^ 2 := by
      intro t ht
      rw [factorial_cell_residual c ht]
      have hf := Int.fract_nonneg (1 / t)
      have hf' := (Int.fract_lt_one (1 / t)).le
      have hh : tailS c * Int.fract (1 / t) ≤ 1 / 2 := by
        calc tailS c * Int.fract (1 / t) ≤ (1 / 2) * Int.fract (1 / t) :=
          mul_le_mul_of_nonneg_right hs.le hf
        _ ≤ 1 / 2 := by linarith
      nlinarith [sq_nonneg (1 / 2 - tailS c * Int.fract (1 / t))]
    have hL : 1 ≤ N.factorial := Nat.factorial_pos N
    have hsub : ATK.OmegaGramL2.step N.factorial ⊆ Ioi (0 : ℝ) :=
      fun t ht => (ATK.OmegaGramL2.step_subset _ hL ht).1
    have hi := integrable_res_sq c
    have hm : MeasurableSet (ATK.OmegaGramL2.step N.factorial) := measurableSet_Ioc
    have hconst : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ))
        (ATK.OmegaGramL2.step N.factorial) := by
      unfold ATK.OmegaGramL2.step
      exact integrableOn_const (by simp)
    have hval : ∫ t in ATK.OmegaGramL2.step N.factorial, (1 / 4 : ℝ) = factorialFloor N := by
      unfold ATK.OmegaGramL2.step factorialFloor
      have h : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
      have hle := (one_div_lt_one_div_of_lt h (show (N.factorial : ℝ) < (N.factorial : ℝ) + 1 by linarith)).le
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      simp [smul_eq_mul]
      ring
    rw [← hval]
    calc _ ≤ ∫ t in ATK.OmegaGramL2.step N.factorial, res c t ^ 2 :=
        setIntegral_mono_on hconst (hi.mono_set hsub) hm hpt
      _ ≤ residualSq N c := by
        rw [residualSq_eq_res]
        exact setIntegral_mono_set hi (Eventually.of_forall fun t => sq_nonneg _) hsub.eventuallyLE

theorem factorialFloor_le_DN (N : ℕ) : factorialFloor N ≤ DN N := by
  rw [ATK.GramBaezDuarte.DN_attained]
  exact factorialFloor_le_residualSq _

theorem exactCompression_lt_one (N : ℕ) :
    ATK.RiemannConcrete.exactCompression N < 1 := by
  have h := ATK.RiemannConcrete.exactCompression_step N
  have hp := ATK.RelacionalDN.DN_pos (N + 1)
  have hn := ATK.RelacionalDN.DN_pos N
  by_contra! hh
  have hx := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hn.le
  linarith

theorem schur_normalized_strict (N : ℕ) :
    uN N ^ 2 / (sN N * DN N) < 1 := by
  rw [← exactCompression_eq_schur]
  exact exactCompression_lt_one N

theorem DN_positive_approach_iff :
    (∃ p : ATK.OrientedZero.PositiveApproach, p.trace = DN) ↔ RiemannHypothesis := by
  rw [ATK.NecessidadeRH.rh_iff_DN]
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact ATK.OrientedZero.positive_scalar_limit p
  · intro h
    exact ⟨⟨DN, tendsto_nhdsWithin_iff.mpr
      ⟨h, Eventually.of_forall ATK.RelacionalDN.DN_pos⟩⟩, rfl⟩

theorem DN_uniform_floor_iff_not_RH :
    (∃ L : ℝ, 0 < L ∧ ∀ N, L ≤ DN N) ↔ ¬ RiemannHypothesis := by
  rw [ATK.NecessidadeRH.rh_iff_DN]
  constructor
  · exact ATK.RelacionalDN.cota_uniforme_refuta_O1
  · intro h
    have hne : (⨅ N, DN N) ≠ 0 := fun he =>
      h (ATK.RiemannConcrete.O1_iff_iInf_zero.mpr he)
    have hnn : 0 ≤ ⨅ N, DN N := le_ciInf ATK.Conditional.Riemann.DN_nonneg
    have hb : BddBelow (Set.range DN) := ⟨0, by rintro _ ⟨n, rfl⟩; exact DN_nonneg n⟩
    exact ⟨_, lt_of_le_of_ne hnn (Ne.symm hne), fun n => ciInf_le hb n⟩

#print axioms factorialFloor_pos
#print axioms factorialFloor_le_quarter
#print axioms factorial_cell_residual
#print axioms factorialFloor_le_residualSq
#print axioms factorialFloor_le_DN
#print axioms exactCompression_lt_one
#print axioms schur_normalized_strict
#print axioms DN_positive_approach_iff
#print axioms DN_uniform_floor_iff_not_RH
end ATK.GramSchur

namespace ATK.GramSchur
open ATK.Conditional.Riemann

theorem factorialFloor_eq_inv (N : ℕ) :
    factorialFloor N = 1 / (4 * (N.factorial : ℝ) * ((N.factorial : ℝ) + 1)) := by
  have h : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  unfold factorialFloor
  field_simp
  ring

/-- Cota uniforme em todos os vetores de uma dimensão fixa, não em N. -/
theorem exactCompression_le_one_sub_floor (N : ℕ) :
    ATK.RiemannConcrete.exactCompression N ≤ 1 - factorialFloor (N + 1) := by
  have h := ATK.RiemannConcrete.exactCompression_step N
  have h1 := (ATK.RiemannConcrete.exactCompression_bounds N).2
  have h2 := ATK.RiemannConcrete.DN_le_one N
  have h3 := factorialFloor_le_DN (N + 1)
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)
  rw [mul_one, ← h] at h4
  linarith

theorem schur_normalized_le_one_sub_floor (N : ℕ) :
    uN N ^ 2 / (sN N * DN N) ≤ 1 - factorialFloor (N + 1) := by
  rw [← exactCompression_eq_schur]
  exact exactCompression_le_one_sub_floor N

#print axioms factorialFloor_eq_inv
#print axioms exactCompression_le_one_sub_floor
#print axioms schur_normalized_le_one_sub_floor
end ATK.GramSchur
