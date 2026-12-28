import ATK.MundoHipoteticoExactReplay
namespace ATK.MundoHipotetico
section Leis
variable {α : Type*} (v : α → Prop) (φ ψ χ : Formula α)
theorem implica_transitiva (h1 : (Formula.bin .implica φ ψ).avaliar v)
    (h2 : (Formula.bin .implica ψ χ).avaliar v) : (Formula.bin .implica φ χ).avaliar v :=
  fun hφ => h2 (h1 hφ)


theorem row1977_consumer_replay (h1 : (Formula.bin .implica φ ψ).avaliar v)
    (h2 : (Formula.bin .implica ψ χ).avaliar v) :
    (Formula.bin .implica φ χ).avaliar v := implica_transitiva v φ ψ χ h1 h2
end Leis
end ATK.MundoHipotetico
#print axioms ATK.MundoHipotetico.implica_transitiva
#print axioms ATK.MundoHipotetico.row1977_consumer_replay
