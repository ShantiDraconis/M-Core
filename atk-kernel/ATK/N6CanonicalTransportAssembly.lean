import ATK.N6MultiplicityActions
import ATK.N6CenteredTransport

open Polynomial Complex Filter Topology Metric
open scoped BigOperators
namespace ATK.N6MultiplicityActions

/-- Combine the previous reflected sums and compact-open producer with
explicit multiplicity and height symmetries. Only the canonical product
limit and the actual independent symmetry data are inputs. -/
theorem centered_canonical_witness
    (Z : Set ℂ) (m : Z → ℕ)
    (hZstrip : ∀ z : Z, 0 < (z : ℂ).re ∧ (z : ℂ).re < 1)
    (hZcenter : ∀ z : Z, (z : ℂ) ≠ 1/2)
    (hrZ : ∀ z ∈ Z, 1-z ∈ Z)
    (htZ : ∀ z ∈ Z, 1-(starRingEnd ℂ) z ∈ Z)
    (hrm : ∀ z : Z, m z = m ⟨1-z, hrZ _ z.property⟩)
    (htm : ∀ z : Z, m z = m ⟨1-(starRingEnd ℂ) z, htZ _ z.property⟩)
    (S : ℕ → Finset Z) (T : ℕ → ℝ)
    (hSheight : ∀ n z, z ∈ S n ↔ |(z : ℂ).im| ≤ T n)
    (hS : Tendsto (fun n => (S n).sigma (fun z => (Finset.univ : Finset (Fin (m z))))) atTop atTop)
    (hsum : Summable (fun q : Σ z, Fin (m z) => ‖(q.1 : ℂ)‖⁻¹ ^ 2))
    (Pcan : C(ℂ, ℂ))
    (hcan : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn
        (fun (s : Finset (Σ z, Fin (m z))) w =>
          ∏ q ∈ s, ATK.N6CenteredProduct.genusOne (w/(q.1 : ℂ))) Pcan atTop (closedBall 0 R))
    (A B : ℂ)
    (F : C(ℂ, ℂ))
    (hF : ∀ z, F z = cexp (A+B*(1/2+I*z)) * Pcan (1/2+I*z))
    (hF₀ : F 0 ≠ 0)
    (hFeven : ∀ z, F (-z) = F z) :
    ∃ p : ℕ → ℝ[X], (∀ n, p n ≠ 0) ∧
      (∀ n z, z ∈ ((p n).map (algebraMap ℝ ℂ)).roots → z.im^2 ≤ (1/4 : ℝ)) ∧
      (∀ z₀ R, TendstoUniformlyOn
        (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z)
        (fun z => (F 0)⁻¹ * F z) atTop (closedBall z₀ R)) := by
  let ρ : (Σ z, Fin (m z)) → ℂ := fun q => q.1
  let U : ℕ → Finset (Σ z, Fin (m z)) := fun n => (S n).sigma fun _ => Finset.univ
  have hρ : ∀ q, ρ q ≠ 0 := by
    intro q h
    have hp := (hZstrip q.1).1
    change (0 : ℝ) < (ρ q).re at hp
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl 0 hp)
  obtain ⟨e,f,he,hf,her,hfr⟩ :=
    centered_copy_actions Z m hrZ htZ hrm htm S T hSheight
  let P : Finset (Σ z, Fin (m z)) → C(ℂ, ℂ) := fun s =>
    ⟨fun w => ∏ q ∈ s, ATK.N6CenteredProduct.genusOne (w/ρ q), by
      apply continuous_finset_prod
      intro q hq
      unfold ATK.N6CenteredProduct.genusOne
      fun_prop⟩
  let H : ℕ → C(ℂ, ℂ) := fun n =>
    ⟨fun z => cexp (A+B*(1/2+I*z)) * P (U n) (1/2+I*z), by fun_prop⟩
  have hT : Tendsto H atTop (𝓝 F) := by
    have h := ATK.N6CenteredProduct.transport_canonical P Pcan atTop hcan U hS (1/2) I A B
    have heq : (⟨fun z => cexp (A+B*(1/2+I*z)) * Pcan (1/2+I*z),
        by fun_prop⟩ : C(ℂ, ℂ)) = F := by
      ext z
      exact (hF z).symm
    rw [heq] at h
    exact h
  have hRep : ∀ n z, H n z = cexp (A+B*(1/2+I*z)) *
      ∏ q ∈ U n, ATK.N6CenteredProduct.genusOne ((1/2+I*z)/ρ q) := by
    intro n z
    rfl
  have href : ∀ q, ρ (e q) = 2*(1/2 : ℂ)-ρ q := by
    intro q
    change ((e q).1 : ℂ) = _
    rw [her]
    ring
  obtain ⟨p,hp,hr,hlim⟩ := ATK.N6CenteredProduct.centered_assembly
    ρ (1/2) I A B Complex.I_ne_zero U hS e f he hf href hfr hρ
    (fun q => hZcenter q.1) hsum H F hT hRep hF₀ hFeven (1/4)
    (fun q => ATK.N6CenteredProduct.critical_strip_centered (hZstrip q.1).1 (hZstrip q.1).2)
  exact ⟨p,hp,hr,fun z₀ R => hlim _ (isCompact_closedBall z₀ R)⟩

end ATK.N6MultiplicityActions
#print axioms ATK.N6MultiplicityActions.centered_canonical_witness
