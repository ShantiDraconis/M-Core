import ATK.GramSchur
namespace ATK.Oraculo.RHCompressionTransport
/-- Consume the already-proved concrete cofinal capture equivalence, without
assuming RH or the external GRH proof. -/
theorem compression_from_rh (h : RiemannHypothesis) :
    ATK.RiemannConcrete.CompressionUnbounded :=
  ATK.GramSchur.rh_iff_original_compressionUnbounded.mp h

theorem rh_from_compression (h : ATK.RiemannConcrete.CompressionUnbounded) :
    RiemannHypothesis :=
  ATK.GramSchur.rh_iff_original_compressionUnbounded.mpr h
#print axioms compression_from_rh
#print axioms rh_from_compression
end ATK.Oraculo.RHCompressionTransport
