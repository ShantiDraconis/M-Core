import ATK.SDLogic.Infinity
namespace SDLogic
theorem no_faithful_endpoint_inverse :
    ¬ Function.Injective identify := by
  intro h
  have e : Endpoint.zero = Endpoint.unit := h rfl
  cases e
end SDLogic
#print axioms SDLogic.no_faithful_endpoint_inverse
