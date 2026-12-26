import ATK.ZeroClasses.NewmanOrderBridge

namespace ATK.ZeroClasses.NewmanClosedRay

theorem closed_upper_set_threshold (S : Set ℝ)
    (hne : S.Nonempty) (hb : BddBelow S) (hc : IsClosed S)
    (hu : ∀ x y : ℝ, x ∈ S → x ≤ y → y ∈ S) :
    ∀ t : ℝ, t ∈ S ↔ sInf S ≤ t := by
  have hi : sInf S ∈ S := hc.csInf_mem hne hb
  intro t
  exact ⟨fun ht => csInf_le hb ht, fun ht => hu _ _ hi ht⟩

open ATK.ZeroClasses.PontesRH

theorem newman_of_closed_upper_set
    (hzero : ZerosReais 0 ↔ RiemannHypothesis)
    (hne : ∃ t : ℝ, ZerosReais t)
    (hb : BddBelow {t : ℝ | ZerosReais t})
    (hc : IsClosed {t : ℝ | ZerosReais t})
    (hm : ∀ t s : ℝ, t ≤ s → ZerosReais t → ZerosReais s) :
    PonteDeBruijnNewman := by
  apply ATK.ZeroClasses.NewmanOrderBridge.bridge_of_threshold hzero
  exact closed_upper_set_threshold {t : ℝ | ZerosReais t} hne hb hc
    (fun x y hx hxy => hm x y hxy hx)

end ATK.ZeroClasses.NewmanClosedRay

#print axioms ATK.ZeroClasses.NewmanClosedRay.closed_upper_set_threshold
#print axioms ATK.ZeroClasses.NewmanClosedRay.newman_of_closed_upper_set
