import Lean
import MCore.PrimosCaudaTruncamento

/-!
# Auditoria fail-closed de `MCore.PrimosCaudaTruncamento`

Percorre todas as constantes do namespace `MCore.PrimosCaudaTruncamento` e falha (erro de
elaboração, portanto CI vermelho) se:

* alguma constante do namespace for um `axiom`;
* algum teorema depender de axioma fora de `propext`, `Quot.sound`, `Classical.choice`
  (isto inclui `sorryAx`, que é o que um `sorry` deixa no termo);
* houver menos teoremas do que o mínimo esperado (o módulo não pode encolher sem aviso);
* o teorema principal não tiver exatamente o enunciado registrado abaixo, ou se algum
  teorema do namespace tiver `RH_cauda` como conclusão (o enunciado aberto não pode ser
  afirmado aqui).
-/

open Lean Elab Command Meta

namespace MCore.PrimosCaudaTruncamentoAudit

def permitidos : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

elab "#auditar_namespace " ns:ident minimo:num : command => do
  let env ← getEnv
  let pre := ns.getId
  let mut teoremas : Array Name := #[]
  for (c, info) in env.constants.toList do
    if pre.isPrefixOf c && !c.isInternal then
      match info with
      | .axiomInfo _ => throwError m!"FALHA: axioma declarado no namespace: {c}"
      | .thmInfo t =>
        if t.type.isConstOf ``MCore.PrimosCaudaTruncamento.RH_cauda then
          throwError m!"FALHA: {c} afirma RH_cauda, que tem de continuar só enunciado"
        teoremas := teoremas.push c
      | _ => pure ()
  if teoremas.size < minimo.getNat then
    throwError m!"FALHA: só {teoremas.size} teoremas no namespace (mínimo {minimo.getNat})"
  for t in teoremas.qsort (fun a b => a.toString < b.toString) do
    let axs ← Lean.collectAxioms t
    let fora := axs.filter (fun a => !permitidos.contains a)
    unless fora.isEmpty do
      throwError m!"FALHA: {t} depende de {fora.toList}"
    logInfo m!"OK {t}: {axs.toList}"
  logInfo m!"PRIMOS_CAUDA_TRUNCAMENTO_AUDIT_GREEN: {teoremas.size} teoremas; axiomas ⊆ {permitidos.toList}"

end MCore.PrimosCaudaTruncamentoAudit

open MCore.PrimosCaudaTruncamento in
/-- O enunciado do teorema principal é exatamente este; qualquer mudança quebra a auditoria. -/
example : (¬ PropostaLiteral ∧
    (∀ Q : Nat → Prop, (∀ N, ∀ n, n ≤ N → Q n) ↔ ∀ n, Q n) ∧
    (∀ N, ∃ Q : Nat → Prop, (∀ n, n ≤ N → Q n) ∧ ¬ ∀ n, Q n) ∧
    (∃ Q₁ Q₂ : Nat → Prop, (∀ n, n ≤ 39 → (Q₁ n ↔ Q₂ n)) ∧ (∀ n, Q₁ n) ∧ ¬ ∀ n, Q₂ n) ∧
    (∃ f : Int → Int, (∀ t, f (10 - t) = f t) ∧ ∃ t, f t = 0 ∧ t ≠ 5) ∧
    (∀ P : Prop, ¬ (P ↔ ¬ P)) ∧
    (hasseAte c32a2 500 = true ∧ hasseAte c37a1 500 = true ∧
      hasseAte c389a1 500 = true ∧ hasseAte c5077a1 500 = true) ∧
    (∀ n, n ≤ 6 → 1 ≤ n → caudaDMR n)) :=
  teorema_proposto_formalizado

#auditar_namespace MCore.PrimosCaudaTruncamento 15
