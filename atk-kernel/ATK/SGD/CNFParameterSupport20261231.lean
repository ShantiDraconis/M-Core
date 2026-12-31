import ATK.SGD.CNFSupport20261231

namespace SGD.CNFSupport
open ATK.ModeloPNP ATK.CookLevinReducao SGD.SpecializedHBP

def indices (φ : CNF) : Finset ℕ := (φ.flatten.map Prod.fst).toFinset

theorem mem_indices_iff (φ : CNF) (i : ℕ) : i ∈ indices φ ↔ ∃ C ∈ φ, ∃ l ∈ C, l.1 = i := by
  simp only [indices,List.mem_toFinset,List.mem_map,List.mem_flatten]
  aesop

def minimumBound (φ : CNF) : ℕ := (indices φ).sup (fun i => i+1)

theorem bounded_iff_minimum (n : ℕ) (φ : CNF) : boundedCNF n φ ↔ minimumBound φ ≤ n := by
  rw [minimumBound,Finset.sup_le_iff]
  constructor
  · intro h i hi
    obtain ⟨C,hC,l,hl,rfl⟩ := (mem_indices_iff φ i).mp hi
    exact Nat.succ_le_of_lt (h C hC l hl)
  · intro h C hC l hl
    exact Nat.lt_of_succ_le (h l.1 ((mem_indices_iff φ l.1).mpr ⟨C,hC,l,hl,rfl⟩))

noncomputable def indexEquiv (n : ℕ) (φ : CNF) (h : boundedCNF n φ) :
    Active n φ ≃ {i // i ∈ indices φ} where
  toFun x := ⟨x.1.val,(mem_indices_iff φ x.1.val).mpr x.2⟩
  invFun x := ⟨⟨x.1,by
    obtain ⟨C,hC,l,hl,he⟩ := (mem_indices_iff φ x.1).mp x.2
    rw [← he]
    exact h C hC l hl⟩,(mem_indices_iff φ x.1).mp x.2⟩
  left_inv x := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

theorem activeCard_eq_indices (n : ℕ) (φ : CNF) (h : boundedCNF n φ) :
    activeCard n φ = (indices φ).card := by
  classical
  unfold activeCard
  simpa using Fintype.card_congr (indexEquiv n φ h)

theorem native_satCount_exact_support (n : ℕ) (φ : CNF) (h : minimumBound φ ≤ n) :
    satCount n φ = supportSatCount n φ * 2 ^ (n - (indices φ).card) := by
  have hb := (bounded_iff_minimum n φ).mpr h
  rw [satCount_support_factor n φ hb,activeCard_eq_indices n φ hb]

#print axioms mem_indices_iff
#print axioms bounded_iff_minimum
#print axioms indexEquiv
#print axioms activeCard_eq_indices
#print axioms native_satCount_exact_support
end SGD.CNFSupport
