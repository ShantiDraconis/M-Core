import ATK.ComplementaryBounds
namespace ATK.ComplementaryRoot

def Witness (P : Prop) : Type := PSum P (¬ P)

structure ResidualBridge (P : Prop) where
  residual : ℝ
  nonneg : 0 ≤ residual
  zeroSound : residual = 0 → P
  positiveSound : 0 < residual → ¬ P

def close {P : Prop} (b : ResidualBridge P)
    (e : PSum (b.residual = 0) (0 < b.residual)) : Witness P :=
  match e with
  | .inl h => .inl (b.zeroSound h)
  | .inr h => .inr (b.positiveSound h)

def Root (P : Fin 7 → Prop) : Type := (i : Fin 7) → Witness (P i)

def closeFamily (P : Fin 7 → Prop)
    (b : (i : Fin 7) → ResidualBridge (P i))
    (e : (i : Fin 7) → PSum ((b i).residual = 0) (0 < (b i).residual)) :
    Root P := fun i => close (b i) (e i)

theorem incompatible {P : Prop} (b : ResidualBridge P)
    (h : b.residual = 0) (k : 0 < b.residual) : False :=
  b.positiveSound k (b.zeroSound h)

end ATK.ComplementaryRoot
#print axioms ATK.ComplementaryRoot.close
#print axioms ATK.ComplementaryRoot.closeFamily
#print axioms ATK.ComplementaryRoot.incompatible
