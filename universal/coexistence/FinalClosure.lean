namespace FinalClosure
structure Evidence where
  coverage : Bool
  obligations : Nat
  kernel : Bool
  axioms : Bool
  tests : Bool
  deriving DecidableEq
def finalProof (e : Evidence) : Bool := e.coverage && (e.obligations == 0) && e.kernel && e.axioms
def finalPass (e : Evidence) : Bool := finalProof e && e.tests
def finalFail (e : Evidence) : Bool := !finalPass e
def finalRoot (e : Evidence) : Bool := finalPass e
def closedMath (e : Evidence) : Bool := finalRoot e
def openMath (e : Evidence) : Bool := !closedMath e
theorem no_root_with_obligations (e : Evidence) (h : e.obligations ≠ 0) : finalRoot e = false := by
  simp [finalRoot, finalPass, finalProof, h]
theorem closure_exclusive (e : Evidence) : openMath e = !closedMath e := rfl
theorem root_requires_kernel (e : Evidence) (h : e.kernel = false) : finalRoot e = false := by
  simp [finalRoot, finalPass, finalProof, h]
end FinalClosure
