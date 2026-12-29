import formal.HodgeMaterialProgram
open HodgeStructuralCore HodgeMaterialEndpointProbe HodgeMaterialProgram

-- Candidate row 956: the family is a dependent index, not a universal
-- algebraicity assertion. Keep its fields and the producer premise.
#check GeometricHodgeFamily
#check UniversalGeometricMaterial
#check universalGeometricMaterial_closes
#print axioms universalGeometricMaterial_closes

-- Candidate row 2509: GapData is data for defining the zero class;
-- preserve inclusions and do not infer universal Hodge algebraicity.
#check GapData
#check canonicalHodgeClass_is_algebraic
#print axioms canonicalHodgeClass_is_algebraic

-- Explicitly retain the actual proof-bearing premises.
#check TwoMaterialBridges
#check CompleteMaterialPackage
#check CycleRealization.UniversalCycleProducer
#print axioms CycleRealization.universalCycleProducer_closes_probe
#print axioms universalGeometricMaterial_iff_endpoints
