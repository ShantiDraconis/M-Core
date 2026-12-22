import Coexistence
import OrionUCIF
namespace ShantiCoexistence.InterfaceOrionUCIF
def tagMatrix {W : Type} {n m : Nat} (a : OrionUCIF.Matrix W n m) (s : State) : OrionUCIF.Matrix (Carrier W) n m := fun i j => (a i j,s)
theorem projection {W : Type} {n m : Nat} (a : OrionUCIF.Matrix W n m) (s : State) (i : Fin n) (j : Fin m) : (tagMatrix a s i j).1 = a i j := rfl
theorem pointwise_merge {W : Type} {n m : Nat} (a b : OrionUCIF.Matrix W n m) (op : W → W → W) (s t : State) (i : Fin n) (j : Fin m) : liftBinary op (tagMatrix a s i j) (tagMatrix b t i j) = (op (a i j) (b i j),merge s t) := rfl
end ShantiCoexistence.InterfaceOrionUCIF
