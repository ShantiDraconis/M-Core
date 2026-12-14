import ATK.SDLogic.Logic
namespace SDLogic
structure Bridge (U V : Universe) where
  map : V.Carrier → U.Carrier
  sound : ∀ x, U.Holds (map x) → V.Holds x
theorem transfer {U V : Universe} (b : Bridge U V) : Closed U → Closed V :=
  fun h x => b.sound x (h (b.map x))
def compose {U V W : Universe} (b : Bridge U V) (c : Bridge V W) : Bridge U W :=
  ⟨b.map ∘ c.map, fun x h => c.sound x (b.sound (c.map x) h)⟩
end SDLogic
#print axioms SDLogic.transfer
