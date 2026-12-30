import ATK.LURNI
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

/-! ## Fronteira por múltiplo comum e margem reforçada

A célula recíproca depende apenas da divisibilidade dos índices, não da
escolha factorial. A energia da cauda e da célula dá uma cota simultânea,
sem divisão por um resíduo desconhecido e sem arredondamento.
-/
namespace ATK.GramSchur
open MeasureTheory Set Filter Topology
open ATK.Conditional.Riemann
open ATK.BaezDuarteBridge

noncomputable def cellMass (L : ℕ) : ℝ :=
  1 / (L : ℝ) - 1 / ((L : ℝ) + 1)

theorem cellMass_pos {L : ℕ} (hL : 1 ≤ L) : 0 < cellMass L := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  unfold cellMass
  have := one_div_lt_one_div_of_lt hp (show (L : ℝ) < (L : ℝ) + 1 by linarith)
  linarith

theorem cellMass_lt_one {L : ℕ} (hL : 1 ≤ L) : cellMass L < 1 := by
  have hp : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (1 : ℝ) / L ≤ 1 := (div_le_one (by linarith)).mpr hp
  have h2 : 0 < (1 : ℝ) / ((L : ℝ) + 1) := by positivity
  unfold cellMass
  linarith

theorem commonMultiple_cell_residual {N L : ℕ} (c : Fin N → ℝ)
    (hL : 1 ≤ L) (hdvd : ∀ k : Fin N, k.val + 1 ∣ L)
    {t : ℝ} (ht : t ∈ ATK.OmegaGramL2.step L) :
    res c t = 1 - tailS c * Int.fract (1 / t) := by
  have hF : ATK.GramBaezDuarte.F c t =
      ATK.GramBaezDuarte.S c * Int.fract (1 / t) := by
    rw [ATK.GramBaezDuarte.F_decomp]
    have hz : (∑ k : Fin N, c k * ATK.RhoIndependente.rho (K := ℝ) (k.val + 1) t) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ATK.RelacionalDN.nb_rho_zero_of_dvd (Nat.succ_pos _) (hdvd k) hL ht, mul_zero]
    rw [hz, zero_add]
  change chi t - ATK.GramBaezDuarte.F c t = _
  rw [hF, ATK.RiemannFaithful.chi_of_mem (ATK.OmegaGramL2.step_subset _ hL ht)]
  rfl

theorem cell_tail_pointwise (s f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    1 / 2 - s ^ 2 ≤ (1 - s * f) ^ 2 := by
  have hf2 : f ^ 2 ≤ 1 := by nlinarith [mul_nonneg hf (sub_nonneg.mpr hf')]
  have hh := mul_le_mul_of_nonneg_left hf2 (sq_nonneg s)
  nlinarith [sq_nonneg (1 - 2 * s * f)]

/-- Stronger finite floor simultaneously using the exact cell and tail.
    Any common multiple can be used, including the least common multiple. -/
theorem commonMultiple_floor_le_residualSq {N L : ℕ} (c : Fin N → ℝ)
    (hL : 1 ≤ L) (hdvd : ∀ k : Fin N, k.val + 1 ∣ L) :
    cellMass L / (2 * (1 + cellMass L)) ≤ residualSq N c := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hmpos := cellMass_pos hL
  have hsub : ATK.OmegaGramL2.step L ⊆ Ioi (0 : ℝ) :=
    fun t ht => (ATK.OmegaGramL2.step_subset _ hL ht).1
  have hi := integrable_res_sq c
  have hm : MeasurableSet (ATK.OmegaGramL2.step L) := measurableSet_Ioc
  have hconst : IntegrableOn (fun _ : ℝ => (1 / 2 - tailS c ^ 2 : ℝ))
      (ATK.OmegaGramL2.step L) := by
    unfold ATK.OmegaGramL2.step
    exact integrableOn_const (by simp)
  have hpt : ∀ t ∈ ATK.OmegaGramL2.step L, 1 / 2 - tailS c ^ 2 ≤ res c t ^ 2 := by
    intro t ht
    rw [commonMultiple_cell_residual c hL hdvd ht]
    exact cell_tail_pointwise _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le
  have hval : ∫ t in ATK.OmegaGramL2.step L, (1 / 2 - tailS c ^ 2 : ℝ) =
      cellMass L * (1 / 2 - tailS c ^ 2) := by
    unfold ATK.OmegaGramL2.step cellMass
    have hle := (one_div_lt_one_div_of_lt hp (show (L : ℝ) < (L : ℝ) + 1 by linarith)).le
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    simp [smul_eq_mul]
  have hcell : cellMass L * (1 / 2 - tailS c ^ 2) ≤ residualSq N c := by
    rw [← hval]
    calc _ ≤ ∫ t in ATK.OmegaGramL2.step L, res c t ^ 2 :=
        setIntegral_mono_on hconst (hi.mono_set hsub) hm hpt
      _ ≤ residualSq N c := by
        rw [residualSq_eq_res]
        exact setIntegral_mono_set hi (Eventually.of_forall fun t => sq_nonneg _) hsub.eventuallyLE
  have ht := mul_le_mul_of_nonneg_left (tailS_sq_le c) hmpos.le
  apply (div_le_iff₀ (by linarith : 0 < 2 * (1 + cellMass L))).mpr
  nlinarith only [hcell, ht]

theorem commonMultiple_floor_le_DN {N L : ℕ} (hL : 1 ≤ L)
    (hdvd : ∀ k : Fin N, k.val + 1 ∣ L) :
    cellMass L / (2 * (1 + cellMass L)) ≤ DN N := by
  rw [ATK.GramBaezDuarte.DN_attained]
  exact commonMultiple_floor_le_residualSq _ hL hdvd

theorem factorialFloor_strictly_improved (N : ℕ) :
    factorialFloor N < cellMass N.factorial / (2 * (1 + cellMass N.factorial)) := by
  have hp := cellMass_pos (Nat.factorial_pos N)
  have hlt := cellMass_lt_one (Nat.factorial_pos N)
  change cellMass N.factorial / 4 < _
  apply (lt_div_iff₀ (by linarith : 0 < 2 * (1 + cellMass N.factorial))).mpr
  nlinarith [mul_pos hp (sub_pos.mpr hlt)]

theorem exactCompression_le_commonMultiple {N L : ℕ} (hL : 1 ≤ L)
    (hdvd : ∀ k : Fin (N+1), k.val + 1 ∣ L) :
    ATK.RiemannConcrete.exactCompression N ≤
      1 - cellMass L / (2 * (1 + cellMass L)) := by
  have h := ATK.RiemannConcrete.exactCompression_step N
  have h1 := (ATK.RiemannConcrete.exactCompression_bounds N).2
  have h2 := ATK.RiemannConcrete.DN_le_one N
  have h3 := commonMultiple_floor_le_DN hL hdvd
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)
  rw [mul_one, ← h] at h4
  linarith

#print axioms cellMass_pos
#print axioms cellMass_lt_one
#print axioms commonMultiple_cell_residual
#print axioms cell_tail_pointwise
#print axioms commonMultiple_floor_le_residualSq
#print axioms commonMultiple_floor_le_DN
#print axioms factorialFloor_strictly_improved
#print axioms exactCompression_le_commonMultiple
end ATK.GramSchur

namespace ATK.GramSchur
open ATK.Conditional.Riemann
open Filter Topology

/-- The least common multiple of the actual generator indices, with empty lcm = 1. -/
def generatorLCM (N : ℕ) : ℕ := Finset.univ.lcm (fun k : Fin N => k.val + 1)

theorem generatorLCM_dvd_factorial (N : ℕ) : generatorLCM N ∣ N.factorial := by
  unfold generatorLCM
  exact Finset.lcm_dvd (fun k _ => Nat.dvd_factorial (Nat.succ_pos _) k.isLt)

theorem generatorLCM_pos (N : ℕ) : 1 ≤ generatorLCM N := by
  have h := generatorLCM_dvd_factorial N
  by_contra! hn
  have he : generatorLCM N = 0 := by omega
  rw [he, zero_dvd_iff] at h
  exact (Nat.factorial_pos N).ne' h

theorem dvd_generatorLCM {N : ℕ} (k : Fin N) : k.val + 1 ∣ generatorLCM N := by
  unfold generatorLCM
  exact Finset.dvd_lcm (Finset.mem_univ k)

theorem generatorLCM_floor (N : ℕ) :
    cellMass (generatorLCM N) / (2 * (1 + cellMass (generatorLCM N))) ≤ DN N :=
  commonMultiple_floor_le_DN (generatorLCM_pos N) dvd_generatorLCM

theorem commonMultiple_floor_rational {L : ℕ} (hL : 1 ≤ L) :
    cellMass L / (2 * (1 + cellMass L)) = 1 / (2 * ((L : ℝ) * ((L : ℝ) + 1) + 1)) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have he : cellMass L = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
    unfold cellMass
    field_simp
    <;> ring
  rw [he]
  have hq : (0 : ℝ) < (L : ℝ) * ((L : ℝ) + 1) := by positivity
  field_simp
  <;> ring

theorem generatorLCM_floor_rational (N : ℕ) :
    1 / (2 * ((generatorLCM N : ℝ) * ((generatorLCM N : ℝ) + 1) + 1)) ≤ DN N := by
  rw [← commonMultiple_floor_rational (generatorLCM_pos N)]
  exact generatorLCM_floor N

/-- For all finite N, a rational strictly positive floor for the next defect.
    This fixes the allowed maximum compression without a free parameter. -/
theorem normalized_schur_lcm_bound (N : ℕ) :
    uN N ^ 2 / (sN N * DN N) ≤
      1 - 1 / (2 * ((generatorLCM (N+1) : ℝ) *
        ((generatorLCM (N+1) : ℝ) + 1) + 1)) := by
  rw [← exactCompression_eq_schur, ← commonMultiple_floor_rational (generatorLCM_pos (N+1))]
  exact exactCompression_le_commonMultiple (generatorLCM_pos (N+1)) dvd_generatorLCM

/-- Exact cumulative log capture between arbitrary indices. No assumption
    of strict or even monotone steps is required for this identity. -/
theorem log_capture_blocks (K : ℕ → ℕ) (J : ℕ) :
    (∑ j ∈ Finset.range J, Real.log (DN (K j) / DN (K (j+1)))) =
      Real.log (DN (K 0)) - Real.log (DN (K J)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div
      (ATK.RelacionalDN.DN_pos _).ne' (ATK.RelacionalDN.DN_pos _).ne']
    ring

/-- Any cofinal subsequence has precisely the original concrete defect limit.
    No strict decrease and no per-step positive capture required. -/
theorem O1_iff_cofinal_subsequence (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    Tendsto (fun j => DN (K j)) atTop (𝓝 0) ↔ Tendsto DN atTop (𝓝 0) := by
  constructor
  · intro h
    have he := (ATK.RiemannConcrete.DN_tendsto_iInf.comp hK)
    have hzero : (⨅ n, DN n) = 0 := tendsto_nhds_unique he h
    exact ATK.RiemannConcrete.O1_iff_iInf_zero.mpr hzero
  · intro h
    exact h.comp hK

/-- Original RH consumer replayed for cumulative log capture of arbitrary
    cofinal blocks, not a new unproved assumption about individual steps. -/
theorem rh_iff_cofinal_log_capture (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    RiemannHypothesis ↔ Tendsto
      (fun J => ∑ j ∈ Finset.range J, Real.log (DN (K j) / DN (K (j+1)))) atTop atTop := by
  rw [ATK.NecessidadeRH.rh_iff_DN, ← O1_iff_cofinal_subsequence K hK]
  simp_rw [log_capture_blocks]
  constructor
  · intro h
    have hl : Tendsto (fun J => Real.log (DN (K J))) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨h, Eventually.of_forall fun J => ATK.RelacionalDN.DN_pos (K J)⟩)
    have hh := (Filter.tendsto_neg_atBot_atTop.comp hl).atTop_add
      (tendsto_const_nhds (x := Real.log (DN (K 0))))
    exact hh.congr (fun J => by simp only [Function.comp]; ring)
  · intro h
    have hl : Tendsto (fun J => Real.log (DN (K J))) atTop atBot := by
      have hh := Filter.tendsto_atTop_add_const_left _ (-Real.log (DN (K 0))) h
      refine Filter.tendsto_neg_atTop_atBot.comp hh |>.congr (fun J => ?_)
      simp
    exact (Real.tendsto_exp_atBot.comp hl).congr
      (fun J => by simp [Function.comp, Real.exp_log (ATK.RelacionalDN.DN_pos _)])

theorem dyadic_cofinal : Tendsto (fun j : ℕ => 2 ^ j : ℕ → ℕ) atTop atTop := by
  apply Monotone.tendsto_atTop_atTop
  · intro a b hab
    exact Nat.pow_le_pow_right (by decide) hab
  · intro b
    exact ⟨b, (show b < 2 ^ b from Nat.lt_two_pow_self).le⟩

theorem rh_iff_dyadic_log_capture :
    RiemannHypothesis ↔ Tendsto
      (fun J => ∑ j ∈ Finset.range J, Real.log (DN (2 ^ j) / DN (2 ^ (j+1)))) atTop atTop :=
  rh_iff_cofinal_log_capture _ dyadic_cofinal

#print axioms generatorLCM_dvd_factorial
#print axioms generatorLCM_pos
#print axioms dvd_generatorLCM
#print axioms generatorLCM_floor
#print axioms commonMultiple_floor_rational
#print axioms generatorLCM_floor_rational
#print axioms normalized_schur_lcm_bound
#print axioms log_capture_blocks
#print axioms O1_iff_cofinal_subsequence
#print axioms rh_iff_cofinal_log_capture
#print axioms dyadic_cofinal
#print axioms rh_iff_dyadic_log_capture
end ATK.GramSchur

namespace ATK.GramSchur
open ATK.Conditional.Riemann

theorem generatorLCM_le_factorial (N : ℕ) : generatorLCM N ≤ N.factorial :=
  Nat.le_of_dvd (Nat.factorial_pos N) (generatorLCM_dvd_factorial N)

theorem generatorLCM_floor_strictly_improved (N : ℕ) :
    factorialFloor N <
      1 / (2 * ((generatorLCM N : ℝ) * ((generatorLCM N : ℝ) + 1) + 1)) := by
  have h := factorialFloor_strictly_improved N
  rw [commonMultiple_floor_rational (Nat.factorial_pos N)] at h
  apply h.trans_le
  have hp : (0 : ℝ) < generatorLCM N := by
    exact_mod_cast (show 0 < generatorLCM N from generatorLCM_pos N)
  have hl : (generatorLCM N : ℝ) ≤ N.factorial := by exact_mod_cast generatorLCM_le_factorial N
  apply one_div_le_one_div_of_le (by positivity)
  have hmul := mul_le_mul hl (show (generatorLCM N : ℝ) + 1 ≤ N.factorial + 1 by linarith)
    (show 0 ≤ (generatorLCM N : ℝ) + 1 by positivity) (show 0 ≤ (N.factorial : ℝ) by positivity)
  linarith

theorem generatorLCM_five : generatorLCM 5 = 60 := by decide

theorem DN_five_exact_rational_floor : (1 / 7322 : ℝ) ≤ DN 5 := by
  have h := generatorLCM_floor_rational 5
  rw [generatorLCM_five] at h
  norm_num at h ⊢
  exact h

#print axioms generatorLCM_le_factorial
#print axioms generatorLCM_floor_strictly_improved
#print axioms generatorLCM_five
#print axioms DN_five_exact_rational_floor
end ATK.GramSchur

namespace ATK.GramSchur
open ATK.Conditional.Riemann
open Filter Topology Set

noncomputable def blockLoss (K : ℕ → ℕ) (j : ℕ) : ℝ :=
  1 - DN (K (j+1)) / DN (K j)

theorem blockLoss_step (K : ℕ → ℕ) (j : ℕ) :
    DN (K (j+1)) = (1 - blockLoss K j) * DN (K j) := by
  unfold blockLoss
  field_simp [(ATK.RelacionalDN.DN_pos _).ne']
  <;> ring

theorem blockLoss_nonneg (K : ℕ → ℕ) (hK : Monotone K) (j : ℕ) :
    0 ≤ blockLoss K j := by
  unfold blockLoss
  have h := ATK.RiemannConcrete.DN_antitone (hK (Nat.le_succ j))
  have h' : DN (K (j+1)) / DN (K j) ≤ 1 :=
    (div_le_one (ATK.RelacionalDN.DN_pos _)).mpr h
  linarith

theorem blockLoss_tail_bound (K : ℕ → ℕ) (hK : Monotone K) (M J : ℕ) :
    DN (K M) - DN (K (M+J)) ≤
      DN (K M) * ∑ j ∈ Finset.range J, blockLoss K (M+j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := blockLoss_step K (M+J)
    have hdec := ATK.RiemannConcrete.DN_antitone (hK (Nat.le_add_right M J))
    have hmul := mul_le_mul_of_nonneg_right hdec (blockLoss_nonneg K hK (M+J))
    change DN (K (M+J+1)) = _ at hstep
    have he : M + (J + 1) = M + J + 1 := by omega
    rw [he]
    linarith only [ih, hstep, hmul]

/-- A finite ceiling of the relative capture would give a strictly positive
finite-index tail floor. This rules it out when the concrete defect tends to zero. -/
theorem blockLoss_unbounded_of_O1 (K : ℕ → ℕ) (hK : Monotone K)
    (hcof : Tendsto K atTop atTop) (h : Tendsto DN atTop (𝓝 0)) :
    ∀ B : ℝ, ∃ J : ℕ, B < ∑ j ∈ Finset.range J, blockLoss K j := by
  classical
  let T : ℕ → ℝ := fun J => ∑ j ∈ Finset.range J, blockLoss K j
  by_contra! hb
  obtain ⟨B, hB⟩ := hb
  have hbd : BddAbove (Set.range T) := ⟨B, by
    rintro _ ⟨J, rfl⟩
    exact hB J⟩
  obtain ⟨a, ⟨M, rfl⟩, hM⟩ := exists_lt_of_lt_csSup (Set.range_nonempty T)
    (show sSup (Set.range T) - 1 / 2 < sSup (Set.range T) by linarith)
  have htail : ∀ J : ℕ, (∑ j ∈ Finset.range J, blockLoss K (M+j)) ≤ 1 / 2 := by
    intro J
    have htop := le_csSup hbd (Set.mem_range_self (M+J))
    change T (M+J) ≤ _ at htop
    have he : T (M+J) = T M + ∑ j ∈ Finset.range J, blockLoss K (M+j) :=
      Finset.sum_range_add _ M J
    rw [he] at htop
    linarith
  have hfloor : ∀ n : ℕ, M ≤ n → DN (K M) / 2 ≤ DN (K n) := by
    intro n hn
    obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := blockLoss_tail_bound K hK M J
    have h2 := mul_le_mul_of_nonneg_left (htail J) (DN_nonneg (K M))
    linarith
  have hlim : Tendsto (fun j => DN (K j)) atTop (𝓝 0) := h.comp hcof
  have hzero : DN (K M) / 2 ≤ 0 := ge_of_tendsto hlim
    ((eventually_ge_atTop M).mono fun n hn => hfloor n hn)
  linarith [ATK.RelacionalDN.DN_pos (K M)]

theorem rh_iff_cofinal_relative_capture (K : ℕ → ℕ) (hK : Monotone K)
    (hcof : Tendsto K atTop atTop) :
    RiemannHypothesis ↔
      ∀ B : ℝ, ∃ J : ℕ, B < ∑ j ∈ Finset.range J, blockLoss K j := by
  constructor
  · intro h
    exact blockLoss_unbounded_of_O1 K hK hcof (ATK.NecessidadeRH.rh_iff_DN.mp h)
  · intro h
    apply rh_de_minorante_blocos K (blockLoss K)
      (fun j => le_of_eq (blockLoss_step K j))
    apply Monotone.tendsto_atTop_atTop
    · refine monotone_nat_of_le_succ fun j => ?_
      rw [Finset.sum_range_succ]
      linarith [blockLoss_nonneg K hK j]
    · intro B
      obtain ⟨J, hJ⟩ := h B
      exact ⟨J, hJ.le⟩

theorem rh_iff_dyadic_relative_capture :
    RiemannHypothesis ↔
      ∀ B : ℝ, ∃ J : ℕ, B < ∑ j ∈ Finset.range J, blockLoss (fun j => 2 ^ j) j :=
  rh_iff_cofinal_relative_capture _ (fun _ _ h => Nat.pow_le_pow_right (by decide) h) dyadic_cofinal

theorem rh_iff_original_compressionUnbounded :
    RiemannHypothesis ↔ ATK.RiemannConcrete.CompressionUnbounded := by
  have h := rh_iff_cofinal_relative_capture id monotone_id Filter.tendsto_id
  unfold ATK.RiemannConcrete.CompressionUnbounded
  have he : ∀ j, blockLoss id j = ATK.RiemannConcrete.exactCompression j := by
    intro j
    unfold blockLoss ATK.RiemannConcrete.exactCompression
    rw [if_neg (ATK.RelacionalDN.DN_pos _).ne']
    rfl
  simp_rw [he] at h
  exact h

#print axioms blockLoss_step
#print axioms blockLoss_nonneg
#print axioms blockLoss_tail_bound
#print axioms blockLoss_unbounded_of_O1
#print axioms rh_iff_cofinal_relative_capture
#print axioms rh_iff_dyadic_relative_capture
#print axioms rh_iff_original_compressionUnbounded
end ATK.GramSchur

namespace ATK.GramSchur
open ATK.Conditional.Riemann
open Filter Topology

/-- The true squared variational defect is already on the finite-to-null
branch. The symmetric balance cannot hide divergence here, since DN ≤ 1. -/
theorem rh_iff_unit_dual_balance :
    RiemannHypothesis ↔ Tendsto
      (fun N => ATK.LURNI.realBalance (DN N) 1) atTop (𝓝 0) :=
  ATK.NecessidadeRH.rh_iff_DN.trans
    (ATK.LURNI.real_balance_unit_limit_iff DN DN_nonneg ATK.RiemannConcrete.DN_le_one).symm

theorem DN_dual_balance_positive (N : ℕ) :
    0 < ATK.LURNI.realBalance (DN N) 1 := by
  have h := (ATK.LURNI.real_balance_unit_squeeze (DN_nonneg N) (ATK.RiemannConcrete.DN_le_one N)).1
  exact (ATK.RelacionalDN.DN_pos N).trans_le h

theorem DN_dual_dominance_nonpos (N : ℕ) :
    ATK.LURNI.realDominance (DN N) 1 ≤ 0 :=
  (ATK.LURNI.real_dominance_nonpos_iff (DN_nonneg N) (by norm_num)).mpr
    (ATK.RiemannConcrete.DN_le_one N)

#print axioms rh_iff_unit_dual_balance
#print axioms DN_dual_balance_positive
#print axioms DN_dual_dominance_nonpos
end ATK.GramSchur
