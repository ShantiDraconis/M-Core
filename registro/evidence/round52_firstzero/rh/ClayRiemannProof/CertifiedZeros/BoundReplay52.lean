import ClayRiemannProof.CertifiedZeros.CrudeBound
open Complex Metric Set
namespace ClayRiemannProof.CertifiedZeros.BoundReplay52
open ClayRiemannProof.CertifiedZeros.CrudeBound
-- Copied literal historical t0, z0. The independent analytic bound does not need the
-- numerical zero certificate or its repeated 150 interval evaluations.
def t0 : ℚ := 141347251417 / 10 ^ 10
noncomputable def z0 : ℂ := (1 / 2 : ℂ) + (((t0 : ℚ) : ℝ) : ℂ) * I

theorem z0_re : z0.re = 1 / 2 := by simp [z0]
theorem z0_im : z0.im = ((t0 : ℚ) : ℝ) := by simp [z0]

theorem disk_components {w : ℂ} (hw : w ∈ closedBall z0 (2 / 5)) :
    (1/10 : ℝ) ≤ w.re ∧ w.re ≤ 9/10 ∧
    (1373/100 : ℝ) ≤ w.im ∧ w.im ≤ 727/50 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - z0)).trans hw
  have h2 := (Complex.abs_im_le_norm (w - z0)).trans hw
  rw [sub_re, z0_re] at h1
  rw [sub_im, z0_im] at h2
  obtain ⟨a,b⟩ := abs_le.mp h1
  obtain ⟨c,d⟩ := abs_le.mp h2
  norm_num [t0] at c d
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exact_disk_bound (w : ℂ) (hw : w ∈ closedBall z0 (2 / 5)) :
    ‖riemannZeta w‖ ≤ ((191 / 25 : ℚ) : ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := disk_components hw
  have hre : 0 < w.re := by linarith
  have him : 0 < w.im := by linarith
  have hne : w ≠ 1 := by intro h; rw [h, one_im] at him; linarith
  have hnorm : ‖w‖ ≤ ((1457 / 100 : ℚ) : ℝ) := by
    have hsq : ‖w‖ ^ 2 ≤ (((1457 / 100 : ℚ) : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have e1 : w.re*w.re ≤ (9/10 : ℝ)^2 := by nlinarith
      have e2 : w.im*w.im ≤ (727/50 : ℝ)^2 := by nlinarith
      norm_num at *
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg w) (by norm_num) (by norm_num)).mp hsq
  have hd : ((1373 / 100 : ℚ) : ℝ) ≤ ‖w - 1‖ := by
    have hh := Complex.abs_im_le_norm (w-1)
    rw [sub_im,one_im,sub_zero,abs_of_pos him] at hh
    push_cast
    linarith
  have hc := cota_geral (N := 6) (M := 10) (by norm_num) (by norm_num)
    hre hne hnorm (by norm_num) hd
  rw [← cotaQ_spec (by norm_num)] at hc
  have hq : cotaQ 6 10 (1457/100) (1373/100) ≤ 191/25 := by decide +kernel
  exact hc.trans (by exact_mod_cast hq)

-- The exact original B_nonneg consumer in its fixed disk.
theorem B_nonneg (B : ℝ) (hB : ∀ w ∈ closedBall z0 (2/5), ‖riemannZeta w‖ ≤ B) : 0 ≤ B :=
  (norm_nonneg _).trans (hB z0 (mem_closedBall_self (by norm_num)))

theorem replay_cota : 0 ≤ ((191/25 : ℚ) : ℝ) := B_nonneg _ exact_disk_bound

end ClayRiemannProof.CertifiedZeros.BoundReplay52
#print axioms ClayRiemannProof.CertifiedZeros.BoundReplay52.exact_disk_bound
#print axioms ClayRiemannProof.CertifiedZeros.BoundReplay52.replay_cota
