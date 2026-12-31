import ATK.HodgePolynomialPrincipalOpen20261231

open MvPolynomial Topology
open ATK.HodgePolynomialPrincipalOpen20261231
namespace ATK.HodgePolynomialUnionOpen20261231
noncomputable section

variable {ι κ : Type*}

/-- A nonempty union of principal opens in complex affine space is path connected.
The proof produces an explicit linear combination of at most two of the defining
polynomials, nonzero at both endpoints. It does not suppose that an affine
straight line stays in the open set. -/
theorem unionPrincipalOpen_isPathConnected (p : κ → MvPolynomial ι ℂ)
    (hn : {x : ι → ℂ | ∃ i, eval x (p i) ≠ 0}.Nonempty) :
    IsPathConnected {x : ι → ℂ | ∃ i, eval x (p i) ≠ 0} := by
  obtain ⟨x,ix,hx⟩ := hn
  refine ⟨x,⟨ix,hx⟩,?_⟩
  intro y hy
  obtain ⟨iy,hy⟩ := hy
  have hc : ∃ q : MvPolynomial ι ℂ,
      eval x q ≠ 0 ∧ eval y q ≠ 0 ∧
      ({u : ι → ℂ | eval u q ≠ 0} : Set (ι → ℂ)) ⊆
        {u : ι → ℂ | ∃ i, eval u (p i) ≠ 0} := by
    by_cases hxy : eval y (p ix) ≠ 0
    · exact ⟨p ix,hx,hxy,fun u hu => ⟨ix,hu⟩⟩
    push_neg at hxy
    have hall (c : ℂ) :
        ({u : ι → ℂ | eval u (p ix + C c * p iy) ≠ 0} : Set (ι → ℂ)) ⊆
          {u : ι → ℂ | ∃ i, eval u (p i) ≠ 0} := by
      intro u hu
      change eval u (p ix + C c * p iy) ≠ 0 at hu
      change ∃ i, eval u (p i) ≠ 0
      by_contra! hh
      apply hu
      simp only [map_add,map_mul,eval_C,hh, mul_zero,add_zero]
    by_cases ha : eval x (p ix + C 1 * p iy) ≠ 0
    · refine ⟨p ix + C 1 * p iy,ha,?_,hall 1⟩
      simpa [hxy] using hy
    · push_neg at ha
      refine ⟨p ix + C 2 * p iy,?_,?_,hall 2⟩
      · intro hb
        apply hx
        simp only [map_add,map_mul,eval_C,one_mul] at ha hb
        linear_combination 2 * ha - hb
      · simp [hxy,hy]
  obtain ⟨q,hqx,hqy,hq⟩ := hc
  exact ((principalOpen_isPathConnected q ⟨x,hqx⟩).joinedIn x hqx y hqy).mono hq

#print axioms unionPrincipalOpen_isPathConnected
end
end ATK.HodgePolynomialUnionOpen20261231
