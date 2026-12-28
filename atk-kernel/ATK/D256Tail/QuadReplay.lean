import ATK.D256Tail.PairReplay
import ATK.D256Tail.HistoricalVector
import ATK.D256Tail.BVectorBoundary
open Finset
namespace ATK.D256Tail.Scaled
set_option maxHeartbeats 0

def entryFixed (F : ℕ → ℕ → IV) (i j : Fin 256) : IV :=
  let h := i.val+1
  let k := j.val+1
  let d := Nat.gcd h k
  scale (F (h/d) (k/d)) (coeffInt i*coeffInt j) (10^8*(d:ℤ))

theorem entryFixed_correct (F : ℕ → ℕ → IV)
    (hF : ∀ h k : ℕ, 0<h → 0<k → mem precision (gramApprox h k (h*k)) (F h k))
    (i j : Fin 256) :
    mem precision (historicalC i * approxG 256 i j * historicalC j) (entryFixed F i j) := by
  let h := i.val+1
  let k := j.val+1
  let d := Nat.gcd h k
  have hh : 0<h := by dsimp [h]; omega
  have hk : 0<k := by dsimp [k]; omega
  have hd : 0<d := Nat.gcd_pos_of_pos_left k hh
  have ha : 0<h/d := Nat.div_gcd_pos_of_pos_left k hh
  have hb : 0<k/d := Nat.div_gcd_pos_of_pos_right h hk
  have H := mem_scale (p:=coeffInt i*coeffInt j) (q:=10^8*(d:ℤ)) (by positivity) (hF (h/d) (k/d) ha hb)
  have hr := gramApprox_gcd_reduction h k hh hk
  dsimp only at hr
  unfold entryFixed
  change mem precision (historicalC i*gramApprox h k (Nat.lcm h k)*historicalC j) _
  rw [hr]
  unfold historicalC
  change mem precision _ (scale (F (h/d) (k/d)) (coeffInt i*coeffInt j) (10^8*(d:ℤ)))
  push_cast at H
  convert H using 1
  ring
  norm_num

def entryNat (F : ℕ → ℕ → IV) (i j : ℕ) : IV :=
  if hi : i<256 then if hj : j<256 then entryFixed F ⟨i,hi⟩ ⟨j,hj⟩ else ⟨0,0⟩ else ⟨0,0⟩

def rowFixed (F : ℕ → ℕ → IV) (i : ℕ) : IV := isum (entryNat F i) 256
def quadFixed (F : ℕ → ℕ → IV) : IV := isum (rowFixed F) 256

theorem rowFixed_correct (F : ℕ → ℕ → IV)
    (hF : ∀ h k : ℕ, 0<h → 0<k → mem precision (gramApprox h k (h*k)) (F h k))
    (i : Fin 256) :
    mem precision (∑ j : Fin 256, historicalC i*approxG 256 i j*historicalC j) (rowFixed F i.val) := by
  let g (j : ℕ) : ℝ := if hj : j<256 then historicalC i*approxG 256 i ⟨j,hj⟩*historicalC ⟨j,hj⟩ else 0
  have h := mem_isum (S:=precision) (entryNat F i.val) g 256 (fun j hj => by
    unfold g entryNat
    simp only [dif_pos i.isLt,dif_pos hj]
    exact entryFixed_correct F hF i ⟨j,hj⟩)
  have he : (∑ j ∈ Finset.range 256,g j)=∑ j : Fin 256, historicalC i*approxG 256 i j*historicalC j := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    simp [g,j.isLt]
  rw [he] at h
  exact h

theorem quadFixed_correct (F : ℕ → ℕ → IV)
    (hF : ∀ h k : ℕ, 0<h → 0<k → mem precision (gramApprox h k (h*k)) (F h k)) :
    mem precision (ATK.OmegaGramRho.quad (approxG 256) historicalC) (quadFixed F) := by
  let g (i : ℕ) : ℝ := if hi : i<256 then ∑ j : Fin 256, historicalC ⟨i,hi⟩*approxG 256 ⟨i,hi⟩ j*historicalC j else 0
  have h := mem_isum (S:=precision) (rowFixed F) g 256 (fun i hi => by
    simp only [g,dif_pos hi]
    exact rowFixed_correct F hF ⟨i,hi⟩)
  have he : (∑ i ∈ Finset.range 256,g i)= ATK.OmegaGramRho.quad (approxG 256) historicalC := by
    unfold ATK.OmegaGramRho.quad
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [g,i.isLt]
  rw [he] at h
  exact h

theorem concreteQuad_correct :
    mem precision (ATK.OmegaGramRho.quad (approxG 256) historicalC) (quadFixed pairFixed) :=
  quadFixed_correct pairFixed pairFixed_correct

theorem certD256_of_integer (F : ℕ → ℕ → IV)
    (hF : ∀ h k : ℕ, 0<h → 0<k → mem precision (gramApprox h k (h*k)) (F h k))
    (h : (quadFixed F).hi ≤ 991745306206800000000000000000) : ATK.ProdutorO1.CertD256 := by
  apply ATK.D256Tail.certD256_of_quad
  have H := (quadFixed_correct F hF).2
  have h' : ((quadFixed F).hi:ℝ) ≤ 991745306206800000000000000000 := by exact_mod_cast h
  unfold precision at H
  norm_num at H
  linarith

#print axioms concreteQuad_correct
#print axioms certD256_of_integer
end ATK.D256Tail.Scaled
