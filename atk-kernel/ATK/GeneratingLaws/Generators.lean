import ATK.GeneratingLaws.Core
namespace ATK.GeneratingLaws
noncomputable def generator_of_law (L : GeneratingLaw) (h : ∀ x : L.Domain, ∃ w : L.Witness x, L.Valid x w) : Realized L := fun x => ⟨Classical.choose (h x), Classical.choose_spec (h x)⟩
end ATK.GeneratingLaws
