import ATK.BealFermatRegular
import ATK.BealCaixasReflexao

/-!
# Subelos de Beal

Duas famílias, ambas com equivalência no kernel:

1. **Triplos de expoentes** `BealFor x y z`: `Beal ↔ ∀ x y z > 2, BealFor x y z`
   (`ATK.BealPartial.beal_iff_forall_bealFor`). Provado (`bealFor_mdc`) sempre que
   `mdc(x, y, z)` é divisível por algum `d ∈ {3, 4, 5, 7, 11, 13, 17, 19}` (FLT para esses `d`).
   O resto é o residual `mdc ≤ 2` (O2), aberto.
2. **Caixas** `bealCaixa B` (todas as variáveis `≤ B`): `Beal ↔ ∀ B, bealCaixa B`
   (`ATK.UnifiedObligations.beal_iff_caixas`). Provado para `B ≤ 10` (`caixa_ate_dez`).
-/

namespace ATK.SubelosBeal

open ATK.BealPartial ATK.UnifiedObligations

/-- **Triplo coberto**: se `d ∣ mdc(x, y, z)` com `d` entre os expoentes com FLT no kernel,
vale `BealFor x y z`. -/
theorem bealFor_mdc {d x y z : ℕ}
    (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19)
    (h : d ∣ Nat.gcd x (Nat.gcd y z)) : BealFor x y z := by
  have hx : d ∣ x := h.trans (Nat.gcd_dvd_left _ _)
  have hy : d ∣ y := h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hz : d ∣ z := h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  rcases hd with rfl | rfl | hd
  · exact beal_expoentes_mult3 hx hy hz
  · exact beal_expoentes_mult4 hx hy hz
  · exact ATK.BealFermatRegular.beal_expoentes_mult hd hx hy hz

/-- Caixas são monótonas. -/
theorem caixa_mono {B B' : ℕ} (h : B ≤ B') (hB : bealCaixa B') : bealCaixa B :=
  fun a b c x y z ha hb hc hx hy hz => hB a b c x y z (ha.trans h) (hb.trans h) (hc.trans h)
    (hx.trans h) (hy.trans h) (hz.trans h)

/-- **Subelo provado**: toda caixa `B ≤ 10`. -/
theorem caixa_ate_dez {B : ℕ} (h : B ≤ 10) : bealCaixa B :=
  caixa_mono h ATK.BealCaixasReflexao.caixa10

end ATK.SubelosBeal

#print axioms ATK.SubelosBeal.bealFor_mdc
#print axioms ATK.SubelosBeal.caixa_ate_dez
