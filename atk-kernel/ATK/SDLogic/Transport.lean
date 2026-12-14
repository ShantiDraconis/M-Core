import ATK.SDLogic.Equivalence
namespace SDLogic
theorem chain {U V W : Universe} (b : Bridge U V) (c : Bridge V W) :
    Closed U → Closed W := transfer (compose b c)
end SDLogic
#print axioms SDLogic.chain
