import ATK.SGD.SpecializedHBP20261231
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Card

/-! Exact finite support of the native CNF. Unused coordinates are retained
as a factor of the original satisfying assignment space. No complexity
separation is inferred. -/
namespace SGD.CNFSupport
open ATK.ModeloPNP ATK.CookLevinReducao SGD.SpecializedHBP

variable (n : ℕ) (φ : CNF)

def Occurs (i : Fin n) : Prop := ∃ C ∈ φ, ∃ l ∈ C, l.1 = i.val

abbrev Active := {i : Fin n // Occurs n φ i}
abbrev Free := {i : Fin n // ¬ Occurs n φ i}

noncomputable def supportEquiv : (Fin n → Bool) ≃
    (Active n φ → Bool) × (Free n φ → Bool) := by
  classical
  exact Equiv.piEquivPiSubtypeProd (Occurs n φ) (fun _ => Bool)

noncomputable def liftActive (a : Active n φ → Bool) : Fin n → Bool :=
  (supportEquiv n φ).symm (a, fun _ => false)

theorem eval_agree_on_support (hb : boundedCNF n φ) (u v : Fin n → Bool)
    (h : ∀ i, Occurs n φ i → u i = v i) : evalCNF n φ u = evalCNF n φ v := by
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_true_iff,evalCNF_true_iff]
  constructor
  · intro hu C hC
    obtain ⟨l,hl,he⟩ := hu C hC
    refine ⟨l,hl,?_⟩
    have hv := hb C hC l hl
    have ho : Occurs n φ ⟨l.1,hv⟩ := ⟨C,hC,l,hl,rfl⟩
    simpa [extendValuation,hv, ← h _ ho] using he
  · intro hv C hC
    obtain ⟨l,hl,he⟩ := hv C hC
    refine ⟨l,hl,?_⟩
    have hu := hb C hC l hl
    have ho : Occurs n φ ⟨l.1,hu⟩ := ⟨C,hC,l,hl,rfl⟩
    simpa [extendValuation,hu, h _ ho] using he

theorem eval_support_projection (hb : boundedCNF n φ) (v : Fin n → Bool) :
    evalCNF n φ v = evalCNF n φ (liftActive n φ (supportEquiv n φ v).1) := by
  apply eval_agree_on_support n φ hb
  intro i hi
  classical
  simp [liftActive,supportEquiv,Equiv.piEquivPiSubtypeProd,hi]

noncomputable def satisfyingEquiv (hb : boundedCNF n φ) :
    {v : Fin n → Bool // evalCNF n φ v = true} ≃
    {a : Active n φ → Bool // evalCNF n φ (liftActive n φ a) = true} × (Free n φ → Bool) where
  toFun v := (⟨(supportEquiv n φ v.1).1,
    (eval_support_projection n φ hb v.1).symm.trans v.2⟩,(supportEquiv n φ v.1).2)
  invFun v := ⟨(supportEquiv n φ).symm (v.1.1,v.2), by
    rw [eval_support_projection n φ hb, Equiv.apply_symm_apply]
    exact v.1.2⟩
  left_inv v := by
    apply Subtype.ext
    exact (supportEquiv n φ).symm_apply_apply v.1
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((supportEquiv n φ).apply_symm_apply (v.1.1,v.2))
    · change (supportEquiv n φ ((supportEquiv n φ).symm (v.1.1,v.2))).2 = v.2
      exact congrArg Prod.snd ((supportEquiv n φ).apply_symm_apply (v.1.1,v.2))

noncomputable def activeCard : ℕ := by
  classical
  exact Fintype.card (Active n φ)

noncomputable def supportSatCount : ℕ := by
  classical
  exact Fintype.card {a : Active n φ → Bool // evalCNF n φ (liftActive n φ a) = true}

/-- Exact multiplicity of the residual free coordinates, for every native
formula, not just particular truth tables. -/
theorem satCount_support_factor (hb : boundedCNF n φ) :
    satCount n φ = supportSatCount n φ * 2 ^ (n - activeCard n φ) := by
  classical
  have h := Fintype.card_congr (satisfyingEquiv n φ hb)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] at h
  have hc : Fintype.card (Free n φ) = n - Fintype.card (Active n φ) := by
    simp [Active,Free,Fintype.card_subtype_compl]
  rw [hc] at h
  unfold satCount supportSatCount activeCard
  rw [← Fintype.card_subtype]
  exact h

/-- Replay original SAT membership using only occurring coordinates. -/
theorem native_sat_iff_support_count_positive (hb : boundedCNF n φ) :
    codCNF φ ∈ SAT ↔ 0 < supportSatCount n φ := by
  rw [native_sat_iff_positive_count n φ hb, satCount_support_factor n φ hb]
  exact Nat.mul_pos_iff_of_pos_right (by positivity)

#print axioms eval_agree_on_support
#print axioms eval_support_projection
#print axioms satisfyingEquiv
#print axioms satCount_support_factor
#print axioms native_sat_iff_support_count_positive
end SGD.CNFSupport
