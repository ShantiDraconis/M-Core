import Mathlib.NumberTheory.LSeries.RiemannZeta

#check riemannZeta
#check riemannZeta_one_sub

theorem shantiMathlibSmoke (s : ℂ) : riemannZeta s = riemannZeta s := rfl

#print axioms shantiMathlibSmoke
#eval "MATHLIB_IMPORT_SMOKE_PASS"
