import ATK.GapGrafo

open SimpleGraph ATK.TerceiroTemplo
namespace ATK.D8ExactReplay

abbrev V := Fin 256
def adj (x y : V) : Prop := ∃ i : Fin 8, x.val ^^^ y.val = 2 ^ i.val

instance (x y : V) : Decidable (adj x y) := by unfold adj; infer_instance

def cube : SimpleGraph V where
  Adj := adj
  symm := ⟨fun x y h => by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by rwa [Nat.xor_comm]⟩⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hi⟩ := h
    rw [Nat.xor_self] at hi
    have hp : 0 < (2 : ℕ) ^ i.val := by positivity
    omega⟩

instance : DecidableRel cube.Adj := fun x y => inferInstanceAs (Decidable (adj x y))

def parent (x : V) : V := ⟨(x.val &&& (x.val - 1)) % 256, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem parent_ok : ∀ x : V, x ≠ 0 → parent x < x ∧ cube.Adj x (parent x) := by
  decide

theorem reach_zero (n : ℕ) : ∀ x : V, x.val = n → cube.Reachable x 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hz : x = 0
    · subst x
      exact SimpleGraph.Reachable.rfl
    · obtain ⟨hlt, ha⟩ := parent_ok x hz
      have hs : (parent x).val < n := by rw [← hx]; exact hlt
      exact ha.reachable.trans (ih _ hs _ rfl)

theorem connected : cube.Connected where
  preconnected := fun x y => (reach_zero _ x rfl).trans (reach_zero _ y rfl).symm

def w (x y : V) : ℝ := if cube.Adj x y then 1 else 0

theorem weight_nonnegative : ∀ x y, 0 ≤ w x y := by
  intro x y
  unfold w
  split <;> norm_num

theorem weight_edge : ∀ x y, cube.Adj x y → (1:ℝ) ≤ w x y := by
  intro x y h
  simp [w, h]

theorem cardV : Fintype.card V = 256 := by simp [V]

theorem original_consumer (f : V → ℝ) :
    ∑ v, (f v - media f) ^ 2 ≤ (65536:ℝ) * energia w f := by
  have h := ATK.GapGrafo.poincare_grafo (G := cube) (w := w) (c := 1)
    connected weight_nonnegative (by norm_num) weight_edge f
  norm_num [cardV] at h
  exact h

theorem constant_nonzero_energy : energia w (fun _ => (1:ℝ)) = 0 := by
  simp [energia]

theorem constant_nonzero_norm : (∑ _v : V, (1:ℝ)^2) = 256 := by
  simp

theorem no_unanchored_coercivity (c : ℝ) (hc : 0 < c) :
    ¬ ∀ f : V → ℝ, c * (∑ v, (f v)^2) ≤ energia w f := by
  intro h
  have h1 := h (fun _ => (1:ℝ))
  rw [constant_nonzero_energy, constant_nonzero_norm] at h1
  linarith

#print axioms parent_ok
#print axioms connected
#print axioms weight_nonnegative
#print axioms weight_edge
#print axioms original_consumer
#print axioms no_unanchored_coercivity
end ATK.D8ExactReplay
