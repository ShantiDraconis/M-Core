import ATK.SDLogic.Transport
import ATK.SDLogic.Residual
namespace SDLogic
theorem certified_closure {I : Type*} [Fintype I] (v : I → Bool)
    (P : I → Prop) (sound : ∀ i, v i = true → P i)
    (h : ATK.Closure.ExactCoverage.residual v = 0) : ∀ i, P i :=
  ATK.Closure.ExactCoverage.sound_closure v P sound h
end SDLogic
#print axioms SDLogic.certified_closure
