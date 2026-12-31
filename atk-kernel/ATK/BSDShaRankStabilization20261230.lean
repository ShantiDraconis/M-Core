import ATK.BSDShaLayerDimensions20261230
import ATK.BSDShaLCMExhaustion20261230
open Classical
namespace ATK.BSDShaLayerDimensions
variable (G : Type*) [AddCommGroup G]
open ATK.FiniteTorsionLayers ATK.BSDShaPrimaryStructure

/-- The rank sequence stabilizes for each prime with finite first layer,
without any asserted global exponent. The eventual value need not vanish. -/
theorem primary_rank_stabilizes (p : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    ∃ K d : ℕ, ∀ k ≥ K, imageRank G p k = d := by
  have hanti : Antitone (imageRank G p) :=
    antitone_nat_of_succ_le (fun k => rank_antitone_step G p k hp hf)
  have hnon : ∃ d : ℕ, ∃ k : ℕ, imageRank G p k = d := ⟨imageRank G p 0,0,rfl⟩
  obtain ⟨K,hK⟩ := Nat.find_spec hnon
  refine ⟨K,Nat.find hnon,fun k hk => le_antisymm ?_ ?_⟩
  · rw [←hK]
    exact hanti hk
  · exact Nat.find_min' hnon ⟨k,rfl⟩

/-- A positive stabilization rank forces exponential growth of exact finite
layers. Thus limiting rank zero is a genuinely necessary obstruction,
not a consequence of stabilization alone. -/
theorem positive_rank_tail_card_growth (p K d m : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (h : ∀ k ≥ K, imageRank G p k = d) :
    Nat.card (layer G (p^(K+m))) = Nat.card (layer G (p^K)) * p^(m*d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show K+(m+1)=K+m+1 by omega,successive_card_identity G p (K+m),
      card_image_pow_rank G p (K+m) hp hf, h (K+m) (by omega), ih]
    rw [Nat.succ_mul,pow_add,mul_assoc]

/-- A positive eventual dimension forces unbounded cardinality, with an
explicit witness at exponent K+N+1 for every proposed bound N. -/
theorem positive_rank_tail_unbounded (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hd : 0<d)
    (h : ∀ k ≥ K, imageRank G p k = d) :
    ∀ N : ℕ, N < Nat.card (layer G (p^(K+(N+1)))) := by
  intro N
  rw [positive_rank_tail_card_growth G p K d (N+1) hp hf h]
  have hbase : 0<Nat.card (layer G (p^K)) := by
    rw [card_layer_eq_pow_rank_sum G p K hp hf]
    exact pow_pos hp.pos _
  have hpow : N < p^((N+1)*d) := by
    have hh := (N+1).lt_two_pow_self
    have hpd : 2^(N+1) ≤ p^((N+1)*d) :=
      (Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.pow_le_pow_right hp.pos (by nlinarith))
    omega
  exact hpow.trans_le (Nat.le_mul_of_pos_left _ hbase)

#print axioms positive_rank_tail_unbounded
#print axioms primary_rank_stabilizes
#print axioms positive_rank_tail_card_growth
end ATK.BSDShaLayerDimensions
