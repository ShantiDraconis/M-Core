import ATK.N6CenteredAssembly

open Complex Filter Topology
namespace ATK.N6CenteredProduct

/-- Lift a symmetry of zeros to a symmetry of individual multiplicity copies.
Fixed points retain their copies exactly, without artificial doubling. -/
def liftCopies {α : Type*} (m : α → ℕ) (e : α ≃ α)
    (hm : ∀ x, m x = m (e x)) :
    (Σ x, Fin (m x)) ≃ (Σ x, Fin (m x)) :=
  Equiv.sigmaCongr e (fun x => Equiv.cast (congrArg Fin (hm x)))

theorem liftCopies_fst {α : Type*} (m : α → ℕ) (e : α ≃ α)
    (hm : ∀ x, m x = m (e x)) (q : Σ x, Fin (m x)) :
    (liftCopies m e hm q).1 = e q.1 := rfl

theorem liftCopies_mem {α : Type*} (m : α → ℕ) (e : α ≃ α)
    (hm : ∀ x, m x = m (e x)) (T : Finset α)
    (hT : ∀ x, x ∈ T ↔ e x ∈ T) (q : Σ x, Fin (m x)) :
    q ∈ T.sigma (fun x => Finset.univ : (x : α) → Finset (Fin (m x))) ↔
    liftCopies m e hm q ∈ T.sigma (fun x => Finset.univ : (x : α) → Finset (Fin (m x))) := by
  constructor
  · intro h
    apply Finset.mem_sigma.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rw [liftCopies_fst]
    exact (hT q.1).mp (Finset.mem_sigma.mp h).1
  · intro h
    apply Finset.mem_sigma.mpr
    refine ⟨(hT q.1).mpr ?_, Finset.mem_univ _⟩
    simpa only [liftCopies_fst] using (Finset.mem_sigma.mp h).1

/-- Faithful rotation of the open zeta strip to the closed root constraint
used by N6Montagem. It makes no use of RH. -/
theorem critical_strip_centered {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (((ρ-(1/2 : ℂ))/I).im)^2 ≤ (1/4 : ℝ) := by
  rw [Complex.div_I, Complex.neg_im, Complex.mul_I_im, Complex.sub_re]
  have h : ((1/2 : ℂ).re) = (1/2 : ℝ) := by norm_num
  rw [h]
  nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1.le)]

theorem centered_torcao (ρ : ℂ) :
    ((1-(starRingEnd ℂ) ρ)-(1/2 : ℂ))/I =
      (starRingEnd ℂ) ((ρ-(1/2 : ℂ))/I) := by
  rw [Complex.div_I, Complex.div_I]
  simp only [map_neg, map_mul, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

end ATK.N6CenteredProduct
#print axioms ATK.N6CenteredProduct.liftCopies_fst
#print axioms ATK.N6CenteredProduct.liftCopies_mem
#print axioms ATK.N6CenteredProduct.critical_strip_centered
#print axioms ATK.N6CenteredProduct.centered_torcao
