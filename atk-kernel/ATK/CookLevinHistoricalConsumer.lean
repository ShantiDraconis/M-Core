import ATK.CookLevinNP

namespace ATK.CookLevinReducao

/-- Exact conclusion of `cookLevin_de_computavel` at source commit f44aa158bf5.
The original computation hypothesis about the older particular map `fCL` is not
needed for this consumer: the later explicit polynomial-time tableau reduction
proves the identical Cook–Levin statement in the same Boolean-word model.
This does not assert that the old `fCL` implementation is itself certified. -/
theorem cookLevin_de_computavel_unconditional :
    ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  ATK.CookLevinNP.cookLevin

#print axioms cookLevin_de_computavel_unconditional
end ATK.CookLevinReducao
