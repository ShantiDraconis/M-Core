import ATK.ObligationChains

/-!
# A lógica dos sete: classe de cada enunciado e o que isso diz sobre "solução clássica"

Duas frentes pedidas pelo titular (22/12/2026), registradas separadamente.

## Frente B — classe lógica

* `Pi01 φ`: `φ` equivale a `∀ n, P n` com `P` decidível.
* **Beal é Π⁰₁** (`beal_pi01`), pelas caixas finitas decidíveis (`caixaDec`).
* `pi01_falso_certificado`: se um Π⁰₁ é falso, existe `n` com `P n` falso, e esse `n` é um
  certificado finito verificável por computação.

Consequência (metateorema, não formalizado aqui porque o kernel não tem cálculo de provas): uma
teoria que prova toda verdade Σ⁰₁ (PA, ZFC) refuta qualquer Π⁰₁ falso. Logo, se um Π⁰₁ como Beal
fosse **independente** de ZFC, ele seria **verdadeiro** em `ℕ`. "Independente" nunca significa "sem
resposta" para Beal (nem para RH, que também é Π⁰₁ pela literatura: Davis–Matiyasevich–Robinson;
essa equivalência ainda não está no kernel: `RH_Pi01` fica PROOF_REQUIRED).

Para P vs NP (Π⁰₂) e para NS, YM e Hodge (quantificam funções reais ou variedades) uma prova de
independência precisaria de modelos não padrão de partes da análise e de consistência relativa; por
Gödel II nenhuma dessas teorias prova a própria consistência, então qualquer resultado desse tipo
seria relativo. Nada disso está no kernel.

## Frente A — ataque lógico por redução, contradição e transferência

Registrado em `docs/convergencia-unificada/LOGICA_DOS_SETE.md`, por w_i, com a lacuna exata.
-/

open ATK.UnifiedObligations ATK.ObligationChains

namespace ATK.LogicaClassica

/-- `φ` é Π⁰₁: equivale a `∀ n, P n` com `P` decidível. -/
def Pi01 (φ : Prop) : Prop := ∃ (P : ℕ → Prop) (_ : DecidablePred P), φ ↔ ∀ n, P n

/-- Um Π⁰₁ falso tem certificado finito. -/
theorem pi01_falso_certificado {φ : Prop} {P : ℕ → Prop} [DecidablePred P] (h : φ ↔ ∀ n, P n)
    (hφ : ¬ φ) : ∃ n, decide (P n) = false := by
  by_contra hc
  push Not at hc
  exact hφ (h.mpr fun n => by simpa using hc n)

/-- E reciprocamente: um certificado finito refuta o Π⁰₁. -/
theorem certificado_refuta {φ : Prop} {P : ℕ → Prop} [DecidablePred P] (h : φ ↔ ∀ n, P n)
    {n : ℕ} (hn : decide (P n) = false) : ¬ φ := by
  intro hφ
  have := h.mp hφ n
  simp [this] at hn

/-- A caixa decidível equivale à caixa de Beal. -/
theorem caixaDec_iff (B : ℕ) : caixaDec B ↔ bealCaixa B := by
  constructor
  · exact caixa_de_dec
  · intro h a ha b hb c hc x hx y hy z hz a0 b0 c0 x2 y2 z2 he hg
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    have hc' := Finset.mem_range.mp hc; have hx' := Finset.mem_range.mp hx
    have hy' := Finset.mem_range.mp hy; have hz' := Finset.mem_range.mp hz
    obtain ⟨p, hp, hpa, hpb, hpc⟩ :=
      h a b c x y z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        a0 b0 c0 x2 y2 z2 he
    have : p ∣ Nat.gcd (Nat.gcd a b) c := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpc
    rw [hg] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Beal é Π⁰₁.** -/
theorem beal_pi01 : Pi01 ATK.Conditional.Beal.BealConjectureQ :=
  ⟨caixaDec, inferInstance, beal_iff_caixas.trans (forall_congr' fun B => (caixaDec_iff B).symm)⟩

/-- Um contraexemplo de Beal, se existir, é uma caixa finita que `decide` rejeita. -/
theorem beal_falso_certificado (h : ¬ ATK.Conditional.Beal.BealConjectureQ) :
    ∃ B, decide (caixaDec B) = false :=
  pi01_falso_certificado (beal_iff_caixas.trans (forall_congr' fun B => (caixaDec_iff B).symm)) h

/-- Elo aberto (PROOF_REQUIRED): RH é Π⁰₁ no kernel (Davis–Matiyasevich–Robinson na literatura). -/
def RH_Pi01 : Prop := Pi01 RiemannHypothesis

end ATK.LogicaClassica

#print axioms ATK.LogicaClassica.pi01_falso_certificado
#print axioms ATK.LogicaClassica.certificado_refuta
#print axioms ATK.LogicaClassica.caixaDec_iff
#print axioms ATK.LogicaClassica.beal_pi01
#print axioms ATK.LogicaClassica.beal_falso_certificado
