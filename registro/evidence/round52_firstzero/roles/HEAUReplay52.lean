import HEAU.HL_from_HEAU
theorem exact_placeholder : HEAU.HEAUConjecture := True.intro
theorem replay_HEAU : True := HEAU.HEAU_implies_HL exact_placeholder
#print axioms exact_placeholder
#print axioms replay_HEAU
