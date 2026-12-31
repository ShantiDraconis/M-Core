import ATK.FracoesSATMedia
import ATK.SATGeneral55
open Finset
namespace ATK.Fracoes.SATSharp55
open ATK.Fracoes.SATMedia

def vars8 : Fin 8 → Fin 3 → Fin 3 := fun _ i => i
def signs8 (c : Fin 8) (i : Fin 3) : Bool := c.val.testBit i.val

theorem injective8 : ∀ c, Function.Injective (vars8 c) := fun _ _ _ h => h

theorem exact_original_consumer :
    8 * (∑ v : Fin 3 → Bool, numSat vars8 signs8 v) = 7*8*2^3 :=
  media_sete_oitavos vars8 signs8 injective8

theorem sharp_all_eight : ∀ v : Fin 3 → Bool, numSat vars8 signs8 v = 7 := by decide

def repeatVars : Fin 2 → Fin 3 → Fin 1 := fun _ _ => 0
def oppositeSigns (c : Fin 2) (_ : Fin 3) : Bool := c.val == 1

theorem repeated_not_injective : ¬ ∀ c, Function.Injective (repeatVars c) := by
  intro h
  have he : (0 : Fin 3) = 1 := h 0 (by rfl)
  exact (by decide : (0 : Fin 3) ≠ 1) he

theorem repeat_pair_one : ∀ v : Fin 1 → Bool, numSat repeatVars oppositeSigns v = 1 := by decide

theorem no_unrestricted_seven_eighths :
    ¬ ∃ v : Fin 1 → Bool, 7*2 ≤ 8*numSat repeatVars oppositeSigns v := by
  rintro ⟨v,h⟩
  rw [repeat_pair_one] at h
  norm_num at h

theorem no_unrestricted_mean :
    ¬ 8*(∑ v : Fin 1 → Bool, numSat repeatVars oppositeSigns v) = 7*2*2^1 := by decide

#print axioms injective8
#print axioms exact_original_consumer
#print axioms sharp_all_eight
#print axioms repeated_not_injective
#print axioms repeat_pair_one
#print axioms no_unrestricted_seven_eighths
#print axioms no_unrestricted_mean
end ATK.Fracoes.SATSharp55
