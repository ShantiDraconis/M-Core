import ATK.GramSchur

/-! Round 537: exact block Gram identity with the actual Baez-Duarte G and b.
No Schur inverse required. The coefficients are recovered from the full
invertible Gram system; all cross terms are preserved. -/
open Matrix
namespace ATK.SGD.BurnolBlock537

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem energy_of_split_system (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix κ κ ℝ) (u x : ι → ℝ) (v y : κ → ℝ)
    (hA : IsUnit A.det) (hAsym : Aᵀ = A)
    (h1 : A *ᵥ x + B *ᵥ y = u)
    (h2 : Bᵀ *ᵥ x + C *ᵥ y = v) :
    let S := C - Bᵀ * A⁻¹ * B
    let r := v - Bᵀ *ᵥ (A⁻¹ *ᵥ u)
    S *ᵥ y = r ∧
    u ⬝ᵥ x + v ⬝ᵥ y - u ⬝ᵥ (A⁻¹ *ᵥ u) = y ⬝ᵥ (S *ᵥ y) := by
  intro S r
  have hx : x = A⁻¹ *ᵥ u - A⁻¹ *ᵥ (B *ᵥ y) := by
    have ht := congrArg (fun z => A⁻¹ *ᵥ z) h1
    rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec] at ht
    exact eq_sub_of_add_eq ht
  have hr : S *ᵥ y = r := by
    rw [hx, mulVec_sub] at h2
    unfold S r
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    apply eq_sub_of_add_eq
    rw [← h2]
    abel
  refine ⟨hr, ?_⟩
  rw [hx, hr, dotProduct_sub]
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAsym]
  have hs : u ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) = (Bᵀ *ᵥ (A⁻¹ *ᵥ u)) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAinv, dotProduct_mulVec, ← mulVec_transpose]
  rw [hs]
  unfold r
  rw [dotProduct_sub, dotProduct_comm v y, dotProduct_comm (Bᵀ *ᵥ (A⁻¹ *ᵥ u)) y]
  ring

open ATK.GramBaezDuarte (G b DN_eq_gram G_symm)
open ATK.GramSchur (G_isUnit_det G_transpose)
open ATK.Conditional.Riemann (DN)

noncomputable def Bblock (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (G (m+n)).submatrix (Fin.castAdd n) (Fin.natAdd m)

noncomputable def Cblock (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (G (m+n)).submatrix (Fin.natAdd m) (Fin.natAdd m)

noncomputable def Sblock (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Cblock m n - (Bblock m n)ᵀ * (G m)⁻¹ * Bblock m n

noncomputable def rblock (m n : ℕ) : Fin n → ℝ :=
  b (m+n) ∘ Fin.natAdd m - (Bblock m n)ᵀ *ᵥ ((G m)⁻¹ *ᵥ b m)

noncomputable def yblock (m n : ℕ) : Fin n → ℝ :=
  ((G (m+n))⁻¹ *ᵥ b (m+n)) ∘ Fin.natAdd m

/-- The actual Gram matrix and target split into the old coordinates and new block. -/
theorem gram_split (m n : ℕ) :
    fromBlocks (G m) (Bblock m n) (Bblock m n)ᵀ (Cblock m n) =
    (G (m+n)).submatrix (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)) finSumFinEquiv := by
  ext i j
  cases i <;> cases j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Bblock, Cblock, transpose_apply] <;> first | rfl | exact G_symm _ _ _

/-- Native Gram energy difference, exact for every block size. -/
theorem exact_DN_block_Schur (m n : ℕ) :
    Sblock m n *ᵥ yblock m n = rblock m n ∧
      DN m - DN (m+n) = yblock m n ⬝ᵥ (Sblock m n *ᵥ yblock m n) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let M := G (m+n)
  let w := b (m+n)
  let z := M⁻¹ *ᵥ w
  let x := z ∘ Fin.castAdd n
  let y := z ∘ Fin.natAdd m
  let v := w ∘ Fin.natAdd m
  have hz : M *ᵥ z = w := by
    unfold z M
    rw [mulVec_mulVec, mul_nonsing_inv _ (G_isUnit_det _), one_mulVec]
  have hsplit : z ∘ e = Sum.elim x y := by
    funext k; cases k <;> rfl
  have hw : w ∘ e = Sum.elim (b m) v := by
    funext k; cases k <;> rfl
  have heq : fromBlocks (G m) (Bblock m n) (Bblock m n)ᵀ (Cblock m n) *ᵥ Sum.elim x y =
      Sum.elim (b m) v := by
    rw [gram_split, ← hsplit]
    change (M.submatrix e e) *ᵥ (z ∘ e) = _
    rw [submatrix_mulVec_equiv]
    have he : ((z ∘ e) ∘ e.symm) = z := by funext j; simp [Function.comp_def]
    rw [he, hz, hw]
  rw [fromBlocks_mulVec] at heq
  have h1 : G m *ᵥ x + Bblock m n *ᵥ y = b m := by
    funext i
    exact congrFun heq (Sum.inl i)
  have h2 : (Bblock m n)ᵀ *ᵥ x + Cblock m n *ᵥ y = v := by
    funext i
    exact congrFun heq (Sum.inr i)
  have h := energy_of_split_system (G m) (Bblock m n) (Cblock m n) (b m) x v y
    (G_isUnit_det _) (G_transpose _) h1 h2
  have ha : w ⬝ᵥ z = b m ⬝ᵥ x + v ⬝ᵥ y := by
    rw [← comp_equiv_dotProduct_comp_equiv w z e, hw, hsplit, sumElim_dotProduct_sumElim]
  refine ⟨h.1, ?_⟩
  rw [DN_eq_gram, DN_eq_gram]
  change 1 - b m ⬝ᵥ ((G m)⁻¹ *ᵥ b m) - (1 - w ⬝ᵥ z) = _
  rw [ha]
  change 1 - b m ⬝ᵥ ((G m)⁻¹ *ᵥ b m) - (1 - (b m ⬝ᵥ x + v ⬝ᵥ y)) =
    y ⬝ᵥ ((Cblock m n - (Bblock m n)ᵀ * (G m)⁻¹ * Bblock m n) *ᵥ y)
  rw [← h.2]
  ring

/-- Exact definition of BurnolTransferencia.blockEnergy at adjacent m,m+n:
the cumulative one-step Gram gains equal the quadratic block Schur gain. -/
theorem block_energy_eq_schur (m n : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Ico 1 (m+n), ATK.GramSchur.uN k ^ 2 / ATK.GramSchur.sN k) -
    (∑ k ∈ Finset.Ico 1 m, ATK.GramSchur.uN k ^ 2 / ATK.GramSchur.sN k) =
      yblock m n ⬝ᵥ (Sblock m n *ᵥ yblock m n) := by
  have h := (exact_DN_block_Schur m n).2
  rw [ATK.GramSchur.DN_telescopia m hm,
    ATK.GramSchur.DN_telescopia (m+n) (by omega)] at h
  linarith

#print axioms energy_of_split_system
#print axioms gram_split
#print axioms exact_DN_block_Schur
#print axioms block_energy_eq_schur
end ATK.SGD.BurnolBlock537

