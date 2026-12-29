import ATK.D256Tail.ShiftCoefficientTable
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail

theorem profile_swap (h k P : ℕ) :
    profile h k P = profile k h P := by
  funext u
  unfold profile
  rw [mul_comm]

theorem gramApprox_swap (h k : ℕ) :
    gramApprox h k (h*k) = gramApprox k h (k*h) := by
  unfold gramApprox separatedTail moment
  rw [Nat.mul_comm k h,profile_swap h k]

namespace Scaled
def symTaylorPair (h k : ℕ) : IV :=
  if h≤k then taylorPair h k else taylorPair k h

theorem symTaylorPair_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision (gramApprox h k (h*k)) (symTaylorPair h k) := by
  unfold symTaylorPair
  split
  · exact taylorPair_correct h k hh hk
  · rw [gramApprox_swap]
    exact taylorPair_correct k h hk hh

/-- Block of a row; block correctness can be checked without materializing
the whole 256×256 quadratic sum in a single kernel reduction. -/
def rowBlock (F : ℕ → ℕ → IV) (i start width : ℕ) : IV :=
  isum (fun j => entryNat F i (start+j)) width

theorem rowBlock_correct (F : ℕ → ℕ → IV)
    (hF : ∀ h k : ℕ, 0<h → 0<k → mem precision (gramApprox h k (h*k)) (F h k))
    (i : Fin 256) (start width : ℕ) :
    mem precision (∑ j ∈ Finset.range width,
      if hj : start+j<256 then historicalC i*approxG 256 i ⟨start+j,hj⟩*historicalC ⟨start+j,hj⟩ else 0)
      (rowBlock F i.val start width) := by
  unfold rowBlock
  apply mem_isum
  intro j hj
  unfold entryNat
  simp only [dif_pos i.isLt]
  split
  next h => exact entryFixed_correct F hF i ⟨start+j,h⟩
  next h => simp [mem]

theorem isum_split (f : ℕ → IV) (a b : ℕ) :
    isum f (a+b) = add (isum f a) (isum (fun i => f (a+i)) b) := by
  induction b with
  | zero => cases isum f a; simp [isum,add]
  | succ b ih =>
    rw [Nat.add_succ,isum,isum,ih]
    unfold add
    simp
    omega

theorem rowBlock_split (F : ℕ → ℕ → IV) (i start a b : ℕ) :
    rowBlock F i start (a+b) =
      add (rowBlock F i start a) (rowBlock F i (start+a) b) := by
  unfold rowBlock
  rw [isum_split]
  simp only [Nat.add_assoc]

#print axioms gramApprox_swap
#print axioms symTaylorPair_correct
#print axioms rowBlock_correct
#print axioms rowBlock_split
end Scaled
end ATK.D256Tail
