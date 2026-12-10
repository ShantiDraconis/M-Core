#!/bin/sh
set -eu
retry() {
  attempt=1
  until "$@"; do
    [ "$attempt" -lt 3 ] || return 1
    echo "RETRY attempt=$attempt command=$*"
    attempt=$((attempt+1))
    sleep 10
  done
}

cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
if [ ! -f lake-manifest.json ]; then retry lake update; fi
retry lake exe cache get

cat > /data/formal/atk/SU215.lean <<'SU215_EOF'
import Mathlib
open Filter Topology
namespace MCore.RH.SU215
theorem rational_margin : (0:ℝ) < 4171/8838 ∧ 4171/8838 < 1 := by
  norm_num
theorem block_bound (d e l : ℝ) (hl : 0 < l)
    (ha : (4419:ℝ)/100000 ≤ d*l)
    (hb : e*(2*l) ≤ (4667:ℝ)/100000) :
    e ≤ (4667/8838)*d := by
  apply (le_of_mul_le_mul_right _ hl)
  nlinarith
theorem block_dissipation (D : ℕ → ℝ) (L q : ℝ)
    (hL : 0 ≤ L) (hq : 0 < q)
    (hD : ∀ n, L ≤ D n)
    (hlim : Tendsto D atTop (𝓝 L))
    (hblock : ∀ n, 0 < D n → ∃ m > n, D m ≤ (1-q)*D n) :
    L = 0 := by
  by_contra hn
  have hp : 0 < L := lt_of_le_of_ne hL (Ne.symm hn)
  have he : 0 < q * L / 2 := by positivity
  have hev : ∀ᶠ n in atTop, D n < L + q * L / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn'⟩ := eventually_atTop.1 hev
  obtain ⟨m, _, hc⟩ := hblock n (lt_of_lt_of_le hp (hD n))
  have hg := hD m
  have hd := hn' n le_rfl
  have hmul := mul_le_mul_of_nonneg_left (hD n) hq.le
  nlinarith
end MCore.RH.SU215
#print axioms MCore.RH.SU215.rational_margin
#print axioms MCore.RH.SU215.block_bound
#print axioms MCore.RH.SU215.block_dissipation
SU215_EOF
lake env lean /data/formal/atk/SU215.lean > /data/formal/atk/SU215.log 2>&1 || { cat /data/formal/atk/SU215.log; exit 1; }
cat /data/formal/atk/SU215.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/SU215.log; then exit 1; fi
echo SU213_SU215_CHECKED_G02_OPEN
lake build ATK.BaezDuarteBridge ATK.GramBaezDuarte ATK.GramExato ATK.ErrosGram ATK.LeisDeGanho > /data/formal/atk/baez-build.log 2>&1 || { tail -80 /data/formal/atk/baez-build.log; exit 1; }
tail -10 /data/formal/atk/baez-build.log
cat > /data/formal/atk/BaezAudit.lean <<'EOF'
import ATK.BaezDuarteBridge
import ATK.GramExato
import ATK.ErrosGram
open Filter Topology
open ATK.Conditional.Riemann ATK.RiemannConcrete
theorem audited_bridge : Tendsto DN atTop (𝓝 0) → RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion
#print axioms audited_bridge
#print axioms ATK.GramBaezDuarte.gram_posDef
#print axioms ATK.GramBaezDuarte.DN_eq_gram
#print axioms ATK.GramBaezDuarte.DN_attained
#print axioms ATK.GramExato.DN_um
#print axioms ATK.GramExato.cauda
#print axioms ATK.GramExato.ganho_estrito_nao_basta
EOF
lake env lean /data/formal/atk/BaezAudit.lean > /data/formal/atk/baez-audit.log 2>&1 || { cat /data/formal/atk/baez-audit.log; exit 1; }
cat /data/formal/atk/baez-audit.log
grep -Fx "'audited_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]" /data/formal/atk/baez-audit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/baez-audit.log; then exit 1; fi
echo BAEZ_AND_GRAM_AUDIT_COMPLETED_O1_OPEN

lake build ATK.Reformulacoes
cat > /data/formal/atk/UniversalCertificateEndpoint.lean <<'EOF'
import ATK.Reformulacoes

namespace MCore.RH.UniversalCertificateEndpoint

def UniversalCertificates : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∃ c : Fin N → ℝ,
    ATK.Conditional.Riemann.residualSq N c ≤ (1 / 2 : ℝ) ^ j

theorem endpoint_iff : RiemannHypothesis ↔ UniversalCertificates :=
  ATK.Reformulacoes.rh_iff_certificados

theorem terminal (h : UniversalCertificates) : RiemannHypothesis :=
  endpoint_iff.mpr h

end MCore.RH.UniversalCertificateEndpoint

#print axioms MCore.RH.UniversalCertificateEndpoint.terminal

-- OPEN: construct UniversalCertificates without assuming RH.
-- Requires original ATK build environment; not compiled in this publication.

EOF
lake env lean /data/formal/atk/UniversalCertificateEndpoint.lean > /data/formal/atk/universal-audit.log 2>&1 || { cat /data/formal/atk/universal-audit.log; exit 1; }
cat /data/formal/atk/universal-audit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/universal-audit.log; then exit 1; fi
echo UNIVERSAL_CERTIFICATE_TRANSPORT_CHECKED_PRODUCER_OPEN

cat > /data/formal/atk/SU187.lean <<'AUDIT_SU187'
import Mathlib
namespace MCore.RH.SU187
theorem pair_identity (d v b : ℝ)
    (h₁ : d^2+(v-b)^2 ≠ 0) (h₂ : d^2+(v+b)^2 ≠ 0) :
    (v-b)/(d^2+(v-b)^2)+(v+b)/(d^2+(v+b)^2) =
    2*v*(d^2+v^2-b^2)/((d^2+(v-b)^2)*(d^2+(v+b)^2)) := by
  field_simp <;> ring
theorem disk_bound (δ γ : ℝ) (h : δ^2 ≤ 1/4) :
    δ^2-γ^2+|2*δ*γ| ≤ 1/2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg (|γ|-|δ|), sq_abs γ, sq_abs δ]
theorem regional_numerator (u a b v : ℝ)
    (hu : 1/2 ≤ u) (ha : a+|b| ≤ 1/2) (hv : 0 < v) :
    0 < 2*v*((u-a)^2+v^2-b^2) := by
  have hd : |b| ≤ u-a := by linarith
  have hp : 0 ≤ u-a := le_trans (abs_nonneg b) hd
  have hs : b^2 ≤ (u-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hp (abs_nonneg b)), sq_abs b]
  exact mul_pos (by positivity) (by nlinarith [sq_pos_of_pos hv])
end MCore.RH.SU187
#print axioms MCore.RH.SU187.pair_identity
#print axioms MCore.RH.SU187.disk_bound
#print axioms MCore.RH.SU187.regional_numerator

AUDIT_SU187
lake env lean /data/formal/atk/SU187.lean > /data/formal/atk/SU187.log 2>&1 || { cat /data/formal/atk/SU187.log; exit 1; }
cat /data/formal/atk/SU187.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/SU187.log; then exit 1; fi
echo SU187_CHECKED

cat > /data/formal/atk/MillenniumLogicalAudit.lean <<'AUDIT_MillenniumLogicalAudit'
import Mathlib
namespace MCore.MillenniumLogicalAudit
theorem conditional_not_terminal : ¬ (∀ P Q : Prop, (P → Q) → Q) := by
  intro h
  exact h False False (fun x => x)
theorem recognition_not_entailed : ¬ (∀ M C : Prop, M → C) := by
  intro h
  exact h True False True.intro
theorem finite_prefix (N : ℕ) : ∃ P : ℕ → Prop, (∀ n ≤ N, P n) ∧ ¬ (∀ n, P n) := by
  refine ⟨fun n => n ≤ N, fun n hn => hn, ?_⟩
  intro h
  have hh := h (N+1)
  omega
end MCore.MillenniumLogicalAudit

AUDIT_MillenniumLogicalAudit
lake env lean /data/formal/atk/MillenniumLogicalAudit.lean > /data/formal/atk/MillenniumLogicalAudit.log 2>&1 || { cat /data/formal/atk/MillenniumLogicalAudit.log; exit 1; }
cat /data/formal/atk/MillenniumLogicalAudit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/MillenniumLogicalAudit.log; then exit 1; fi
echo MillenniumLogicalAudit_CHECKED


lake build ATK.MCNFFalta ATK.MCNFParameterRecovery ATK.ClosedMathCEZ ATK.ClosedMathToro ATK.EspectroToro ATK.Projetores ATK.JensenTuran ATK.GramExato ATK.Reformulacoes ATK.RHTerminal ATK.ZeroClasses.Unilateral ATK.ZeroClasses.PontesRH
cat > /data/formal/atk/UnconditionalProof.lean <<'MCNF_RH_EOF'
import ATK.MCNFFalta
import ATK.MCNFParameterRecovery
import ATK.ClosedMathCEZ
import ATK.ClosedMathToro
import ATK.EspectroToro
import ATK.Projetores
import ATK.JensenTuran
import ATK.GramExato
import ATK.Reformulacoes
import ATK.RHTerminal
import ATK.ZeroClasses.Unilateral
import ATK.ZeroClasses.PontesRH

/-!
# Unified independent RH endpoint
All historical routes are alternatives, not additional obligations.
Gram certificates, compact Euler–Maclaurin exclusion, height induction,
and unilateral Mertens bounds converge on the classical proposition.
The sole canonical outstanding obligation is Producer.
No independent inhabitant is established here.
-/
namespace MCore.RH.UnconditionalProof

def Producer : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∃ c : Fin N → ℝ,
    ATK.Conditional.Riemann.residualSq N c ≤ (1 / 2 : ℝ) ^ j

theorem producer_iff_rh : Producer ↔ _root_.RiemannHypothesis :=
  ATK.Reformulacoes.rh_iff_certificados.symm

theorem terminal_of_producer (h : Producer) : _root_.RiemannHypothesis :=
  producer_iff_rh.mp h

theorem merge_alternative (P : Prop) (transport : P → _root_.RiemannHypothesis)
    (h : P) : Producer :=
  producer_iff_rh.mpr (transport h)

-- Recovered concrete transports:
-- ATK.RHTerminal.rh_iff_criterioEM / rh_iff_delta (check namespace).
-- ATK.ZeroClasses.PontesRH.passo_iff_rh
-- ATK.ZeroClasses.Unilateral.rh_of_mertens_le / rh_of_mertens_ge
-- Historical source snapshots in Recovered/Archive.
-- No proof of Producer, no independent final_root, no new kernel audit.
/-- Alternative routes are sufficient individually, not jointly. -/
theorem FINAL_ROOT_of_routes {P Q R S T U : Prop}
    (hp : P → _root_.RiemannHypothesis)
    (hq : Q → _root_.RiemannHypothesis)
    (hr : R → _root_.RiemannHypothesis)
    (hs : S → _root_.RiemannHypothesis)
    (ht : T → _root_.RiemannHypothesis)
    (hu : U → _root_.RiemannHypothesis)
    (h : P ∨ Q ∨ R ∨ S ∨ T ∨ U) : _root_.RiemannHypothesis := by
  rcases h with h | h | h | h | h | h
  · exact hp h
  · exact hq h
  · exact hr h
  · exact hs h
  · exact ht h
  · exact hu h

/-- MCNF strict-cycle elimination for any covered bad configuration. -/
theorem eliminate_family {A : Type*} (bad : A → Prop) (d : A → ℝ)
    (positive : ∀ x, bad x → 0 < d x)
    (cycle : ∀ x, bad x → ∃ q : ℝ, q < 1 ∧ d x ≤ q * d x) :
    ∀ x, ¬ bad x := by
  intro x hx
  obtain ⟨q, hq, hc⟩ := cycle x hx
  have hz := ATK.MCNF.strict_cycle (le_of_lt (positive x hx)) hq hc
  exact (ne_of_gt (positive x hx)) hz

def externalEnergy (s : ℂ) : ℝ := (s.re - 1 / 2)^2

theorem externalEnergy_pos {s : ℂ} (hs : s ∈ ATK.CEZ.ZE) :
    0 < externalEnergy s := by
  have hn : s.re ≠ 1 / 2 := hs.2
  unfold externalEnergy
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hn)

def ExternalCycle : Prop :=
  ∀ s ∈ ATK.CEZ.ZE, ∃ q : ℝ, q < 1 ∧
    externalEnergy s ≤ q * externalEnergy s

theorem rh_of_externalCycle (h : ExternalCycle) : _root_.RiemannHypothesis := by
  apply ATK.CEZ.rh_iff_externa_vazia.mpr
  rw [Set.eq_empty_iff_forall_notMem]
  exact eliminate_family (fun s => s ∈ ATK.CEZ.ZE) externalEnergy
    (fun _ hs => externalEnergy_pos hs) h

theorem externalCycle_iff_rh : ExternalCycle ↔ _root_.RiemannHypothesis := by
  constructor
  · exact rh_of_externalCycle
  · intro h s hs
    have he := ATK.CEZ.rh_iff_externa_vazia.mp h
    rw [he] at hs
    exact False.elim hs

/-- A natural-valued descent on genuine external zeros suffices. -/
def ExternalDescent : Prop :=
  ∃ h : ATK.CEZ.ZE → ℕ, ∀ x, ∃ y, h y < h x

theorem rh_of_externalDescent (h : ExternalDescent) : _root_.RiemannHypothesis := by
  obtain ⟨rank, step⟩ := h
  have hempty := ATK.Projetores.descida rank step
  apply ATK.CEZ.rh_iff_externa_vazia.mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  exact hempty.false ⟨s, hs⟩

theorem producer_of_mcnf_routes (h : ExternalCycle ∨ ExternalDescent) : Producer := by
  apply producer_iff_rh.mpr
  rcases h with hc | hd
  · exact rh_of_externalCycle hc
  · exact rh_of_externalDescent hd

def ThetaNegativeZeros : Prop :=
  ∀ x : ℂ, ATK.ClosedMath.Jensen.Theta x = 0 →
    x.im = 0 ∧ x.re < 0

theorem theta_iff_producer : ThetaNegativeZeros ↔ Producer :=
  ATK.ClosedMath.Jensen.rh_iff_Theta.symm.trans producer_iff_rh.symm

theorem producer_of_theta (h : ThetaNegativeZeros) : Producer :=
  theta_iff_producer.mp h

end MCore.RH.UnconditionalProof

#print axioms MCore.RH.UnconditionalProof.producer_iff_rh
#print axioms MCore.RH.UnconditionalProof.terminal_of_producer
#print axioms MCore.RH.UnconditionalProof.merge_alternative

#print axioms MCore.RH.UnconditionalProof.FINAL_ROOT_of_routes

#print axioms MCore.RH.UnconditionalProof.eliminate_family

#print axioms MCore.RH.UnconditionalProof.externalCycle_iff_rh

#print axioms MCore.RH.UnconditionalProof.rh_of_externalDescent
#print axioms MCore.RH.UnconditionalProof.producer_of_mcnf_routes

#print axioms MCore.RH.UnconditionalProof.theta_iff_producer

MCNF_RH_EOF
lake env lean /data/formal/atk/UnconditionalProof.lean > /data/formal/atk/mcnf-rh-audit.log 2>&1 || { cat /data/formal/atk/mcnf-rh-audit.log; exit 1; }
cat /data/formal/atk/mcnf-rh-audit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/mcnf-rh-audit.log; then exit 1; fi
echo MCNF_CEZ_TRANSPORT_CHECKED_PRODUCER_OPEN



cat > /data/formal/atk/SU194.lean <<'SU194_EOF'
import Mathlib
namespace MCore.RH.SU194
theorem tolerance_closure (d : ℝ)
    (h : ∀ n : ℕ, |d| ≤ 1 / (2 * (1 + (n : ℝ))^2)) : d = 0 := by
  by_contra hn
  have hp : 0 < |d| := abs_pos.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / |d|)
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 2 * (1 + (n : ℝ))^2 := by positivity
  have h1 := (div_lt_iff₀ hp).mp hn'
  have h2 := (le_div_iff₀ hd).mp (h n)
  have h3 : (n : ℝ) ≤ 2 * (1 + (n : ℝ))^2 := by nlinarith [sq_nonneg (n : ℝ)]
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg d)
  nlinarith
end MCore.RH.SU194
#print axioms MCore.RH.SU194.tolerance_closure

SU194_EOF
lake env lean /data/formal/atk/SU194.lean > /data/formal/atk/SU194.log 2>&1 || { cat /data/formal/atk/SU194.log; exit 1; }
cat /data/formal/atk/SU194.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/SU194.log; then exit 1; fi
echo SU194_CHECKED

node /app/atk-kernel/mcnf/formal/terminal_search.mjs

cd /app/atk-kernel
lake build ATK.LeisDeGanho ATK.BealCompleto ATK.BSDRefinada ATK.AtaqueNS ATK.AtaquePvsNP ATK.HodgeOficial ATK.Conditional.YangMills ATK.ClosedMath
node /app/atk-kernel/mcnf/formal/a55_target_probes.mjs

lake env lean mcnf/formal/A55TransportAudit.lean
