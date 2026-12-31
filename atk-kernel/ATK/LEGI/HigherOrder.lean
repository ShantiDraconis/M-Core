import ATK.LEGI.GeneticReconstruction
-- Serve a: não circularidade do grafo de folhas (posto de dependência) e defeito inteiro < 1 ⇒ 0 (BSD B6/O6); sem baixa.
namespace ATK.LEGI

/-- Higher-order operators, with explicit type levels. -/
def OperatorLevel (X : Type) : Nat → Type
  | 0 => X
  | n+1 => OperatorLevel X n → OperatorLevel X n

/-- A transport is certified only with its pointwise correspondence. -/
structure CertifiedTransport (X Y : Type*) (P : X → Prop) (Q : Y → Prop) where
  map : X → Y
  faithful : ∀ x, P x ↔ Q (map x)

def CertifiedTransport.compose {X Y Z : Type*}
    {P : X → Prop} {Q : Y → Prop} {R : Z → Prop}
    (f : CertifiedTransport X Y P Q) (g : CertifiedTransport Y Z Q R) :
    CertifiedTransport X Z P R :=
  ⟨g.map ∘ f.map, fun x => (f.faithful x).trans (g.faithful (f.map x))⟩

theorem CertifiedTransport.pullback {X Y : Type*}
    {P : X → Prop} {Q : Y → Prop}
    (f : CertifiedTransport X Y P Q) (h : ∀ y, Q y) : ∀ x, P x :=
  fun x => (f.faithful x).mpr (h (f.map x))

/-- A strictly decreasing dependency rank excludes a return to the same node. -/
theorem dependency_no_return {X : Type*} (rank : X → Nat)
    (x y : X) (h : rank y < rank x) : ¬ rank x ≤ rank y :=
  Nat.not_le_of_gt h

theorem exact_from_discrete_defect (d : Nat) (h : (d : ℝ) < 1) : d = 0 := by
  by_contra hn
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hn
  have hr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end ATK.LEGI
