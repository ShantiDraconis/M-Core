import ATK.Oraculo.Folhas20261229
import ATK.Oraculo.FolhasLEGI20261230

namespace ATK.Oraculo.LEGI
open ATK.Termos

/-- Reproduce the exact unchanged original FolhasAbertas consumer. -/
theorem original_folhas_iff_LEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    ATK.Oraculo.FolhasAbertas H Y ↔ FolhasLEGI H Y := by
  constructor
  · intro f
    exact LEGI_of_original_terminal_terms
      ⟨ATK.Oraculo.rh_iff_native_compression.mpr f.rh,
      ATK.Oraculo.beal_iff_exact_even_lift.mpr f.beal,
      ATK.Oraculo.ns_iff_minimal_angular_residual.mpr f.nsO3,
      ATK.Oraculo.pnp_iff_native_length_record.mpr f.pnp,
      f.bsdB6,f.bsdO6,ATK.Oraculo.bsd_refined_iff_real_crossProduct.mpr f.bsdO7,
      f.hodgeB5,f.hodgeO5,f.ymB7,f.ymO8⟩
  · intro f
    let w := original_terminal_terms_of_LEGI f
    exact ⟨ATK.Oraculo.rh_iff_native_compression.mp w.rh,
      ATK.Oraculo.beal_iff_exact_even_lift.mp w.beal,
      ATK.Oraculo.ns_iff_minimal_angular_residual.mp w.nsO3,
      ATK.Oraculo.pnp_iff_native_length_record.mp w.pnp,
      w.bsdB6,w.bsdO6,ATK.Oraculo.bsd_refined_iff_real_crossProduct.mp w.bsdO7,
      w.hodgeB5,w.hodgeO5,w.ymB7,w.ymO8⟩

theorem final_root_iff_LEGI (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ FolhasLEGI H Y := by
  rw [ATK.Oraculo.final_root_iff_folhas,original_folhas_iff_LEGI]

#print axioms original_folhas_iff_LEGI
#print axioms final_root_iff_LEGI
end ATK.Oraculo.LEGI
