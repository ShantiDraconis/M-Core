import ATK.Termos

/-!
W04 / B5: o alvo é o tipo real ATK.Termos.Hodge.ponteB5.
A montagem dos quatro casos está provada. O contraexemplo à interface
abstrata mostra por que os argumentos geométricos precisam ser conectados.

No modelo geométrico clássico, para dimensão complexa d:
- p = 0: as classes vêm das componentes conexas.
- p = 1: teorema de Lefschetz (1,1), com coeficientes racionais.
- p = d - 1 e d ≥ 2: Lefschetz forte identifica H² e H^(2d-2)
  via produto com h^(d-2), onde h é a classe de um divisor amplo.
  Uma classe racional de tipo (d-1,d-1) volta a uma classe racional
  de tipo (1,1), que é de divisor; intersectar com h^(d-2) dá o ciclo.
  Para d = 1, p = 0 já está coberto.
- p = d: classes de pontos; p > d: coomologia nula.

Esses argumentos geométricos acima explicam os campos necessários.
Eles não foram ainda conectados a uma instância fiel de HodgeModel.
Reprodução: colocar este arquivo em atk-kernel/ e rodar lake env lean.
Escopo: montagem tipada; nenhuma obrigação terminal promovida.
-/
open ATK.Conditional.Hodge
namespace MCoreB5Boundary
universe u v
variable (M : HodgeModel.{u, v})
theorem assemble_known_cases
    (codimZero : ∀ X, M.SmoothProjective X → ∀ a : M.Class X 0, M.IsHodge a → M.IsAlgebraic a)
    (divisors : ∀ X, M.SmoothProjective X → ∀ a : M.Class X 1, M.IsHodge a → M.IsAlgebraic a)
    (oneDimensional : ∀ X, M.SmoothProjective X → ∀ p, p + 1 = M.dim X →
      ∀ a : M.Class X p, M.IsHodge a → M.IsAlgebraic a)
    (topAndAbove : ∀ X, M.SmoothProjective X → ∀ p, M.dim X ≤ p →
      ∀ a : M.Class X p, M.IsHodge a → M.IsAlgebraic a) :
    ATK.Termos.Hodge.ponteB5 M := by
  intro X hX p a hRange ha
  by_cases h0 : p = 0
  · subst p
    exact codimZero X hX a ha
  by_cases h1 : p = 1
  · subst p
    exact divisors X hX a ha
  by_cases htop : M.dim X ≤ p
  · exact topAndAbove X hX p htop a ha
  have hNear : p + 1 = M.dim X := by
    rcases hRange with hLow | hHigh <;> omega
  exact oneDimensional X hX p hNear a ha

def bareCountermodel : HodgeModel where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => False

theorem bare_interface_does_not_supply_B5 :
    ¬ ATK.Termos.Hodge.ponteB5 bareCountermodel := by
  intro h
  exact h () True.intro 0 () (Or.inl (by decide)) True.intro

#print axioms assemble_known_cases
#print axioms bare_interface_does_not_supply_B5
end MCoreB5Boundary
