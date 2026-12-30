import ATK.GramSchur
import ATK.RelacionalDN
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# ATK — `D_N` como razão de determinantes de Gram

Seja `Γ_N` a matriz de Gram de `(χ, ρ_1, …, ρ_N)` em `L²(0,∞)`:
`Γ_N = [[⟨χ,χ⟩, bᵀ], [b, G_N]]`, com `⟨χ,χ⟩ = 1`, `b_k = ⟨χ,ρ_k⟩`, `G_N = (⟨ρ_j,ρ_k⟩)`.
Então `D_N = det Γ_N / det G_N` (complemento de Schur), sem hipótese.
-/

open Matrix

namespace ATK.GramDeterminante
open ATK.Conditional.Riemann ATK.GramBaezDuarte

/-- A matriz de Gram aumentada `Γ_N` de `(χ, ρ_1, …, ρ_N)`. -/
noncomputable def gramAug (N : ℕ) : Matrix (Unit ⊕ Fin N) (Unit ⊕ Fin N) ℝ :=
  fromBlocks 1 (replicateRow Unit (b N)) (replicateCol Unit (b N)) (G N)

noncomputable instance invertibleG (N : ℕ) : Invertible (G N) :=
  invertibleOfIsUnitDet (G N) (ATK.GramSchur.G_isUnit_det N)

/-- `det Γ_N = det G_N · D_N`. -/
theorem det_gramAug (N : ℕ) : (gramAug N).det = (G N).det * DN N := by
  rw [gramAug, det_fromBlocks₂₂, DN_eq_gram, Matrix.invOf_eq_nonsing_inv]
  congr 1
  rw [Matrix.det_unique (n := Unit)]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_singleton]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`D_N = det Γ_N / det G_N`.** -/
theorem DN_eq_det_ratio (N : ℕ) : DN N = (gramAug N).det / (G N).det := by
  have h := (ATK.GramSchur.G_isUnit_det N).ne_zero
  rw [det_gramAug]
  field_simp

/-- `G_N` é definida positiva no sentido da Mathlib. -/
theorem G_posDef (N : ℕ) : (G N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, G_symm N j i]
  · have h := ATK.GramBaezDuarte.gram_posDef N
    have hq : star x ⬝ᵥ (G N *ᵥ x) = ATK.OmegaGramRho.quad (G N) x := by
      simp only [star_trivial, dotProduct, mulVec, ATK.OmegaGramRho.quad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hq]
    exact lt_of_le_of_ne (h.1 x) (fun h0 => hx (h.2 x h0.symm))

/-- `det G_N > 0`. -/
theorem det_G_pos (N : ℕ) : 0 < (G N).det := (G_posDef N).det_pos

/-- `det Γ_N > 0`. -/
theorem det_gramAug_pos (N : ℕ) : 0 < (gramAug N).det := by
  rw [det_gramAug]
  exact mul_pos (det_G_pos N) (ATK.RelacionalDN.DN_pos N)

/-- `D_{N+1}/D_N = (det Γ_{N+1} · det G_N)/(det G_{N+1} · det Γ_N)`. -/
theorem DN_succ_ratio (N : ℕ) :
    DN (N + 1) / DN N = ((gramAug (N + 1)).det * (G N).det) / ((G (N + 1)).det * (gramAug N).det) := by
  rw [DN_eq_det_ratio (N + 1), DN_eq_det_ratio N]
  have h1 := (det_G_pos N).ne'
  have h2 := (det_G_pos (N + 1)).ne'
  have h3 := (det_gramAug_pos N).ne'
  field_simp

end ATK.GramDeterminante

#print axioms ATK.GramDeterminante.det_gramAug
#print axioms ATK.GramDeterminante.DN_eq_det_ratio
#print axioms ATK.GramDeterminante.G_posDef
#print axioms ATK.GramDeterminante.det_G_pos
#print axioms ATK.GramDeterminante.det_gramAug_pos
#print axioms ATK.GramDeterminante.DN_succ_ratio
