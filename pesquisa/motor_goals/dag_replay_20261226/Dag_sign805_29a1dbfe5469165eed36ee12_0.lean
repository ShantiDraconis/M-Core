import ATK.AtaqueRH
import Dag_hardy804_9936e671f8da7a5a1d9cabeb_0

set_option maxHeartbeats 200000
namespace Dag_sign805_29a1dbfe5469165eed36ee12_0
theorem witness : (ATK.AtaqueRH.SinalNegativo) := by
  obtain ⟨a, b, ha, hab, hs⟩ := Dag_hardy804_9936e671f8da7a5a1d9cabeb_0.witness 1
  rcases (mul_neg_iff.mp hs) with h | h
  · exact ⟨b, lt_of_lt_of_le zero_lt_one (ha.trans hab), h.2⟩
  · exact ⟨a, lt_of_lt_of_le zero_lt_one ha, h.1⟩
end Dag_sign805_29a1dbfe5469165eed36ee12_0
