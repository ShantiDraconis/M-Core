import Mathlib
namespace MCNF.SemioticBridge
variable {S T X : Type*}
def Faithful (I : S → X) (J : T → X) (f : S → T) : Prop := ∀ s, J (f s) = I s
theorem preserves_equivalence (I : S → X) (J : T → X) (f : S → T) (h : Faithful I J f) (a b : S) :
    J (f a) = J (f b) ↔ I a = I b := by rw [h a, h b]
theorem preserves_error [MetricSpace X] (I : S → X) (J : T → X) (f : S → T) (h : Faithful I J f) (a b : S) :
    dist (J (f a)) (J (f b)) = dist (I a) (I b) := by rw [h a, h b]
theorem faithful_comp {U : Type*} (I : S → X) (J : T → X) (K : U → X) (f : S → T) (g : T → U)
    (h : Faithful I J f) (k : Faithful J K g) : Faithful I K (g ∘ f) := by
  intro s
  exact (k (f s)).trans (h s)
theorem approximate_bridge [MetricSpace X] (I : S → X) (J : T → X) (f : S → T) (a b : S) (u v : ℝ)
    (ha : dist (J (f a)) (I a) ≤ u) (hb : dist (I b) (J (f b)) ≤ v) :
    dist (J (f a)) (J (f b)) ≤ u + dist (I a) (I b) + v := by
  calc
    _ ≤ dist (J (f a)) (I a) + dist (I a) (J (f b)) := dist_triangle _ _ _
    _ ≤ dist (J (f a)) (I a) + (dist (I a) (I b) + dist (I b) (J (f b))) := by
      have ht := dist_triangle (I a) (I b) (J (f b))
      linarith
    _ ≤ _ := by linarith
inductive MissingKind | nullValue | noneValue | undefinedValue | nanValue
inductive Observation (A : Type*) | measured (a : A) | missing (k : MissingKind)
theorem missing_ne_measured {A : Type*} (k : MissingKind) (a : A) :
    Observation.missing k ≠ Observation.measured a := by intro h; cases h
theorem missing_injective {A : Type*} (k l : MissingKind) :
    (Observation.missing k : Observation A) = Observation.missing l ↔ k = l := by
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl
#print axioms preserves_equivalence
#print axioms preserves_error
#print axioms faithful_comp
#print axioms approximate_bridge
#print axioms missing_ne_measured
#print axioms missing_injective
end MCNF.SemioticBridge
