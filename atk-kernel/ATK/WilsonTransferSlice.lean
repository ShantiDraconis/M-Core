import ATK.WilsonSiteReflection
import Mathlib.Data.Fin.Tuple.Basic

/-!
Exact time-slice decomposition of the original periodic Wilson action, with its
ordered spatial/temporal plaquettes and diagonal constants retained. The mixed
plaquette is the comparison between a spatial link on a slice and the next
slice transported by the temporal link gauge field.
-/
namespace ATK.WilsonTransferSlice
open ATK.BaseRedeCalibre ATK.WilsonSiteReflection
open Finset
variable {d L : ℕ} [NeZero L] {G : Type*} [Group G]

def site (t : ZMod L) (x : Sitio d L) : Sitio (d+1) L := Fin.cons t x

def spatial (U : Elos (d+1) L G) (t : ZMod L) : Elos d L G :=
  fun x j => U (site t x) j.succ

def temporal (U : Elos (d+1) L G) (t : ZMod L) : Calibre d L G :=
  fun x => U (site t x) 0

theorem site_shift_time (t : ZMod L) (x : Sitio d L) :
    site t x + e 0 = site (t+1) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [site, e]
  · simp [site, e]

theorem site_shift_space (t : ZMod L) (x : Sitio d L) (j : Fin d) :
    site t x + e j.succ = site t (x+e j) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [site, e, Ne.symm (Fin.succ_ne_zero j)]
  · simp [site, e]

theorem spatial_plaquette_exact (U : Elos (d+1) L G) (t : ZMod L)
    (x : Sitio d L) (i j : Fin d) :
    plaqueta U (site t x) i.succ j.succ =
      plaqueta (spatial U t) x i j := by
  simp [plaqueta, spatial, site_shift_space]

theorem temporal_plaquette_exact (U : Elos (d+1) L G) (t : ZMod L)
    (x : Sitio d L) (j : Fin d) :
    plaqueta U (site t x) 0 j.succ =
      acao (temporal U t) (spatial U (t+1)) x j * (spatial U t x j)⁻¹ := by
  simp [plaqueta, spatial, temporal, acao, site_shift_space, site_shift_time, mul_assoc]

def mixedAction (χ : G → ℝ) (V W : Elos d L G) (h : Calibre d L G) : ℝ :=
  ∑ x : Sitio d L, ∑ j : Fin d, (1 - χ (acao h W x j * (V x j)⁻¹))

theorem mixed_action_one (χ : G → ℝ) (V W : Elos d L G) :
    mixedAction χ V W (fun _ => 1) =
      ∑ x : Sitio d L, ∑ j : Fin d, (1 - χ (W x j * (V x j)⁻¹)) := by
  simp [mixedAction, acao]

theorem local_action (χ : G → ℝ) (hχ : ∀ g : G, χ g⁻¹ = χ g)
    (U : Elos (d+1) L G) (t : ZMod L) (x : Sitio d L) :
    (∑ i : Fin (d+1), ∑ j : Fin (d+1), (1 - χ (plaqueta U (site t x) i j))) =
      (1 - χ 1) +
      2 * (∑ j : Fin d, (1 - χ (acao (temporal U t) (spatial U (t+1)) x j *
          (spatial U t x j)⁻¹))) +
      (∑ i : Fin d, ∑ j : Fin d, (1 - χ (plaqueta (spatial U t) x i j))) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (f := fun j : Fin (d+1) => 1 - χ (plaqueta U (site t x) 0 j)),
    plaqueta_diag, temporal_plaquette_exact]
  have h (i : Fin d) :
      (∑ j : Fin (d+1), (1 - χ (plaqueta U (site t x) i.succ j))) =
      (1 - χ (acao (temporal U t) (spatial U (t+1)) x i *
        (spatial U t x i)⁻¹)) +
      ∑ j : Fin d, (1 - χ (plaqueta (spatial U t) x i j)) := by
    rw [Fin.sum_univ_succ, plaquette_swap U _ 0 i.succ, hχ, temporal_plaquette_exact]
    simp [spatial_plaquette_exact]
  simp_rw [h, sum_add_distrib]
  ring

def siteEquiv : (ZMod L × Sitio d L) ≃ Sitio (d+1) L :=
  Fin.consEquiv (fun _ => ZMod L)

theorem wilson_time_slices (χ : G → ℝ) (hχ : ∀ g : G, χ g⁻¹ = χ g)
    (U : Elos (d+1) L G) :
    wilson χ U =
      ∑ t : ZMod L, (Fintype.card (Sitio d L) * (1 - χ 1) +
        2 * mixedAction χ (spatial U t) (spatial U (t+1)) (temporal U t) +
        wilson χ (spatial U t)) := by
  unfold wilson
  rw [← (siteEquiv (d := d) (L := L)).sum_comp
    (fun x => ∑ i : Fin (d+1), ∑ j : Fin (d+1), (1 - χ (plaqueta U x i j)))]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  change (∑ x : Sitio d L, ∑ i : Fin (d+1), ∑ j : Fin (d+1),
    (1 - χ (plaqueta U (site t x) i j))) = _
  simp only [local_action χ hχ, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mixedAction, mul_sum]

noncomputable def stepAction (χ : G → ℝ) (V W : Elos d L G) (h : Calibre d L G) : ℝ :=
  Fintype.card (Sitio d L) * (1 - χ 1) + 2 * mixedAction χ V W h +
    (wilson χ V + wilson χ W)/2

theorem wilson_exact_step_sum (χ : G → ℝ) (hχ : ∀ g : G, χ g⁻¹ = χ g)
    (U : Elos (d+1) L G) :
    wilson χ U = ∑ t : ZMod L, stepAction χ (spatial U t) (spatial U (t+1)) (temporal U t) := by
  rw [wilson_time_slices χ hχ]
  unfold stepAction
  simp only [sum_add_distrib, ← sum_div]
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun t => wilson χ (spatial U t))
  change (∑ t : ZMod L, wilson χ (spatial U (t+1))) = _ at h
  rw [h]
  ring

theorem step_gauge_reduce {χ : G → ℝ} (hχ : Classe χ)
    (V W : Elos d L G) (h : Calibre d L G) :
    stepAction χ V W h = stepAction χ V (acao h W) (fun _ => 1) := by
  simp [stepAction, mixedAction, acao_one, wilson_invariante hχ]

#print axioms site_shift_time
#print axioms site_shift_space
#print axioms spatial_plaquette_exact
#print axioms temporal_plaquette_exact
#print axioms mixed_action_one
#print axioms local_action
#print axioms wilson_time_slices
#print axioms wilson_exact_step_sum
#print axioms step_gauge_reduce
end ATK.WilsonTransferSlice
