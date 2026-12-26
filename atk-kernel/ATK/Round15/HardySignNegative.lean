import ATK.Round15.HardyDischarge

namespace ATK.Round15

/-- Infinitely many sign changes imply the concrete existential in row 805. -/
theorem row805_exact : ATK.AtaqueRH.SinalNegativo := by
  obtain ⟨a, b, ha, hab, hs⟩ := row804_exact 1
  rcases (mul_neg_iff.mp hs) with h | h
  · exact ⟨b, lt_of_lt_of_le zero_lt_one (ha.trans hab), h.2⟩
  · exact ⟨a, lt_of_lt_of_le zero_lt_one ha, h.1⟩

/-- Original row 805 consumer is closed, with no premise. -/
theorem zero_de_sinalNegativo_closed : ATK.AtaqueRH.zerosReta.Nonempty :=
  ATK.AtaqueRH.zero_de_sinalNegativo row805_exact

#print axioms row805_exact
#print axioms zero_de_sinalNegativo_closed
end ATK.Round15
