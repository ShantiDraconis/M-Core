import ATK.N5TerminalReplay

open Real Set
noncomputable section
namespace ATK.N7KernelObstruction
open ATK.XiPhi ATK.XiCresc ATK.XiMom

theorem Phi_lower {u : ℝ} (hu : 0 ≤ u) : Real.exp (-4*Real.exp (2*u)) ≤ Phi u := by
  have hE : 1 ≤ Real.exp (2*u) := Real.one_le_exp (by positivity)
  have hw : 3 ≤ Real.pi*Real.exp (2*u) := by nlinarith [Real.pi_gt_three]
  have hfac : 1 ≤ 4*(Real.pi*Real.exp (2*u))^2-6*(Real.pi*Real.exp (2*u)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ Real.pi*Real.exp (2*u) by positivity)]
  have hfirst : Real.exp (-4*Real.exp (2*u)) ≤ phiT (cN 0) u := by
    have hc : cN 0 = Real.pi := by simp [cN]
    rw [hc,phiT,hT]
    calc
      _ ≤ Real.exp (u/2-Real.pi*Real.exp (2*u)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_lt_four,Real.exp_pos (2*u)]
      _ ≤ _ := by
        exact le_mul_of_one_le_left (Real.exp_pos _).le hfac
  exact hfirst.trans ((summable_phiT hu).le_tsum 0 (fun n _ => (phiT_pos (cN_gt n) hu).le))

theorem Phi_upper {u : ℝ} (hu : 0 ≤ u) :
    Phi u ≤ 160 * Real.exp (u/2-3/2*Real.exp (2*u)) :=
  (le_abs_self _).trans (Phi_cota hu)

theorem Phi_bounded {u : ℝ} (hu : 0 ≤ u) : |Phi u| ≤ 160 := by
  have h := ATK.N5SubquadraticGrowth.weight_bound Phi (fun u hu => Phi_cota hu)
    (t:=0) (y:=0) hu (by norm_num)
  norm_num at h
  calc
    _ ≤ 160*Real.exp (-u) := h
    _ ≤ 160*1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
    _ = _ := by ring

/-- Four equally-spaced squared positive positions violate the four-point
inequality necessary if all negative thermal parameters have real zeros.
All constants are exact and derived from the original theta kernel. -/
theorem kernel_four_point_violation :
    Phi (10:ℝ) * Phi (Real.sqrt 300)^3 >
      Phi (20:ℝ) * Phi (Real.sqrt 200)^3 := by
  have hy1 : Real.sqrt 200 ≤ 15 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hy2 : Real.sqrt 300 ≤ 18 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hl0 := Phi_lower (show 0 ≤ (10:ℝ) by norm_num)
  have hl2 : Real.exp (-4*Real.exp 36) ≤ Phi (Real.sqrt 300) := by
    refine (Real.exp_le_exp.mpr ?_).trans (Phi_lower (Real.sqrt_nonneg _))
    have h := Real.exp_le_exp.mpr (show 2*Real.sqrt 300 ≤ 36 by linarith)
    linarith
  have hlow : Real.exp (-4*Real.exp 20 -12*Real.exp 36) ≤
      Phi 10 * Phi (Real.sqrt 300)^3 := by
    calc
      _ = Real.exp (-4*Real.exp 20)*(Real.exp (-4*Real.exp 36))^3 := by
        rw [← Real.exp_nat_mul,← Real.exp_add]
        congr 1 <;> ring
      _ ≤ _ := by
        apply mul_le_mul
        · convert hl0 using 1 <;> norm_num
        · exact pow_le_pow_left₀ (Real.exp_pos _).le hl2 3
        · positivity
        · exact (Phi_pos (by norm_num : 0 ≤ (10:ℝ))).le
  have hu3 := Phi_upper (show 0 ≤ (20:ℝ) by norm_num)
  have hu1 : Phi (Real.sqrt 200) ≤ 160*Real.exp (15/2) := by
    refine (Phi_upper (Real.sqrt_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    linarith [Real.exp_pos (2*Real.sqrt 200)]
  have hh160 : (160:ℝ) ≤ Real.exp 160 := by linarith [Real.add_one_le_exp 160]
  have hu3' : Phi 20 ≤ Real.exp (170-3/2*Real.exp 40) := by
    refine hu3.trans ?_
    rw [show (2:ℝ)*20=40 by norm_num,show (20:ℝ)/2=10 by norm_num]
    rw [show (170:ℝ)-3/2*Real.exp 40=160+(10-3/2*Real.exp 40) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh160 (Real.exp_pos _).le
  have hu1' : Phi (Real.sqrt 200) ≤ Real.exp (335/2) := by
    refine hu1.trans ?_
    rw [show (335/2:ℝ)=160+15/2 by norm_num,Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh160 (Real.exp_pos _).le
  have hup : Phi 20*Phi (Real.sqrt 200)^3 ≤ Real.exp (1345/2-3/2*Real.exp 40) := by
    calc
      _ ≤ Real.exp (170-3/2*Real.exp 40)*(Real.exp (335/2))^3 := by
        exact mul_le_mul hu3' (pow_le_pow_left₀ (Phi_pos (Real.sqrt_nonneg _)).le hu1' 3)
          (pow_nonneg (Phi_pos (Real.sqrt_nonneg _)).le _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  have h4 : 16 ≤ Real.exp 4 := by
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) h1 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have h40 : 16*Real.exp 36 ≤ Real.exp 40 := by
    rw [show (40:ℝ)=4+36 by norm_num,Real.exp_add]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have h20 : Real.exp 20 ≤ Real.exp 36 := Real.exp_le_exp.mpr (by norm_num)
  have h36 := Real.pow_div_factorial_le_exp 36 (by norm_num) 2
  norm_num [Nat.factorial] at h36
  refine lt_of_le_of_lt hup (lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hlow)
  linarith

end ATK.N7KernelObstruction
#print axioms ATK.N7KernelObstruction.Phi_lower
#print axioms ATK.N7KernelObstruction.Phi_upper
#print axioms ATK.N7KernelObstruction.Phi_bounded
#print axioms ATK.N7KernelObstruction.kernel_four_point_violation
