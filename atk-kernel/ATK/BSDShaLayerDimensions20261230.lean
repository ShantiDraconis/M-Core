import ATK.BSDShaPrimaryStructure20261230
open scoped BigOperators
namespace ATK.BSDShaLayerDimensions
open ATK.FiniteTorsionLayers ATK.BSDShaPrimaryStructure
open Field Classical
variable (G : Type*) [AddCommGroup G]

theorem imageLayer_killed (p k : ℕ) (x : imageLayer G p k) : p • x = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact x.val.property

noncomputable def imageRank (p k : ℕ) : ℕ :=
  letI := AddCommGroup.zmodModule (imageLayer_killed G p k)
  Module.finrank (ZMod p) (imageLayer G p k)

theorem card_image_pow_rank (p k : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    Nat.card (imageLayer G p k) = p^(imageRank G p k) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (layer G p) := hf
  letI : Module (ZMod p) (imageLayer G p k) :=
    AddCommGroup.zmodModule (imageLayer_killed G p k)
  letI : Fintype (imageLayer G p k) := Fintype.ofFinite _
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  have h := Module.card_eq_pow_finrank (K:=ZMod p) (V:=↥(imageLayer G p k))
  rw [← Nat.card_eq_fintype_card (α:=ZMod p), Nat.card_zmod] at h
  exact h

theorem rank_antitone_step (p k : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    imageRank G p (k+1) ≤ imageRank G p k := by
  have h := imageLayer_card_antitone_step G p k hf
  rw [card_image_pow_rank G p (k+1) hp hf,card_image_pow_rank G p k hp hf] at h
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h

theorem card_layer_eq_pow_rank_sum (p n : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    Nat.card (layer G (p^n)) = p^(∑ k ∈ Finset.range n, imageRank G p k) := by
  induction n with
  | zero =>
    simp only [pow_zero,Finset.range_zero,Finset.sum_empty]
    letI : Unique (layer G 1) :=
      { default := 0
        uniq := fun x => by
          apply Subtype.ext
          change x.val = (0:G)
          have hx : 1 • x.val = 0 := x.property
          simpa only [one_nsmul] using hx }
    simp
  | succ n ih =>
    rw [successive_card_identity G p n, ih,card_image_pow_rank G p n hp hf,
      Finset.sum_range_succ, pow_add]

/-- Successive rank differences are exact nonnegative integers. Identifying
these with cyclic-factor multiplicities uses the finite abelian p-group
classification, not any assumed nondegeneracy of Cassels--Tate. -/
theorem rank_difference_exact (p k : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    (imageRank G p k - imageRank G p (k+1)) + imageRank G p (k+1) = imageRank G p k :=
  Nat.sub_add_cancel (rank_antitone_step G p k hp hf)

#print axioms imageLayer_killed
#print axioms card_image_pow_rank
#print axioms rank_antitone_step
#print axioms card_layer_eq_pow_rank_sum
#print axioms rank_difference_exact
end ATK.BSDShaLayerDimensions
