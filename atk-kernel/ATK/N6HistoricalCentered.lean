import ATK.N6PairIndex
import ATK.N6ZetaConjugate
import ATK.ZeroClasses.Hadamard
namespace ATK.N6HistoricalCentered
open ATK.ZeroClasses.Canonico ATK.N6CenteredSummability Complex

noncomputable def rho (p : ZM) : ℂ := ((p.1 : ATK.ZetaSimetria.Z) : ℂ)
noncomputable def centered (p : ZM) : ℂ := (rho p-(1/2:ℂ))*(-I)

theorem rho_nonzero (p : ZM) : rho p ≠ 0 := by
  intro h
  have hp := p.1.property.2.1
  change 0 < (rho p).re at hp
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

theorem centered_summable : Summable (fun p : ZM => ‖(centered p)⁻¹‖^2) := by
  have h : Summable (fun p : ZM => ‖(rho p)⁻¹‖^2) := by
    convert summable_ZM using 1
    funext p
    simp [rho,norm_inv,one_div,inv_pow]
  have h' := centered_rotated_summable rho rho_nonzero h
  convert h' using 1
  funext p
  simp [centered,norm_inv,norm_mul,Complex.norm_I]

theorem centered_nonzero (p : ZM) : centered p ≠ 0 := by
  have him := ATK.ZetaSimetria.im_ne_zero_of_mem_Z p.1.property
  unfold centered
  apply mul_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  apply sub_ne_zero.mpr
  intro hh
  have hh' := congrArg Complex.im hh
  norm_num [rho] at hh'
  exact him hh'

theorem centered_strip (p : ZM) : (centered p).im^2 ≤ 1/4 := by
  have h0 := p.1.property.2.1
  have h1 := p.1.property.2.2
  change 0 < (rho p).re at h0
  change (rho p).re < 1 at h1
  have hi : (centered p).im = 1/2-(rho p).re := by simp [centered,Complex.mul_im] <;> ring
  rw [hi]
  nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1.le)]


noncomputable def reflect (p : ZM) : ZM :=
  ⟨⟨ATK.ZetaSimetria.tensao p.1.val, ATK.ZetaSimetria.tensao_mem_Z p.1.property⟩,
    ⟨p.2.val, by
      change p.2.val < analyticOrderNatAt riemannZeta (1 - p.1.val)
      rw [ATK.ZeroClasses.JensenLocal.ordemNat_zeta_reflexao p.1.property.2.1 p.1.property.2.2]
      exact p.2.isLt⟩⟩

theorem reflect_rho (p : ZM) : rho (reflect p) = 1-rho p := rfl

theorem reflect_involutive : Function.Involutive reflect := by
  intro p
  have h : (reflect (reflect p)).1 = p.1 := by
    apply Subtype.ext
    exact ATK.ZetaSimetria.tensao_tensao _
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (fun x : ATK.ZetaSimetria.Z =>
    analyticOrderNatAt riemannZeta x.val) h)).mpr rfl)

theorem rho_im_nonzero (p : ZM) : (rho p).im ≠ 0 :=
  ATK.ZetaSimetria.im_ne_zero_of_mem_Z p.1.property

theorem rho_ne_one (p : ZM) : rho p ≠ 1 := by
  intro h
  have hp := p.1.property.2.2
  change (rho p).re < 1 at hp
  rw [h,Complex.one_re] at hp
  exact (lt_irrefl _ hp)

theorem rho_ne_half (p : ZM) : rho p ≠ 1/2 := by
  intro h
  apply rho_im_nonzero p
  rw [h]
  norm_num

theorem rho_summable : Summable (fun p : ZM => ‖(rho p)⁻¹‖^2) := by
  convert summable_ZM using 1
  funext p
  simp [rho,norm_inv,one_div,inv_pow]

theorem canonical_hasProd (s : ℂ) :
    HasProd (fun p : ZM => ATK.N6HadamardPairTransport.E1 (s / rho p)) (Pcan s) := by
  exact (canonico_converge s).hasProd

abbrev PosZM := {p : ZM // 0 < (rho p).im}

noncomputable def pairEquiv : PosZM × Bool ≃ ZM :=
  ATK.N6PairIndex.pairIndex reflect (fun p => (rho p).im) reflect_involutive
    (fun p => by rw [reflect_rho]; simp) rho_im_nonzero

theorem pos_rho_summable : Summable (fun p : PosZM => ‖(rho p.val)⁻¹‖^2) :=
  rho_summable.comp_injective Subtype.val_injective


open ATK.BaseRiemannXi

theorem xi_half_ne_zero : riemannXi (1/2) ≠ 0 := by
  intro h
  have hz := (riemannXi_eq_zero_iff (s := (1/2:ℂ)) (by norm_num) (by norm_num)).mp h
  exact ATK.ZetaSimetria.zeta_ne_zero_real (σ := (1/2:ℝ)) (by norm_num) (by norm_num) (by push_cast; exact hz)

theorem Pcan_half_ne_zero : Pcan (1/2) ≠ 0 := by
  obtain ⟨A,B,h⟩ := ATK.ZeroClasses.Hadamard.xi_hadamard
  intro h0
  apply xi_half_ne_zero
  rw [h,h0,mul_zero]

theorem xi_centered_factor (z : ℂ) :
    riemannXi (1/2+z) = riemannXi (1/2) *
      (∏' p : PosZM, (1-(z/(rho p.val-1/2))^2)) := by
  obtain ⟨A,B,h⟩ := ATK.ZeroClasses.Hadamard.xi_hadamard
  let F : ℂ → ℂ := fun z => riemannXi (1/2+z)/riemannXi (1/2)
  have hF : DifferentiableAt ℂ F 0 := by
    unfold F
    have hc : DifferentiableAt ℂ (fun z : ℂ => 1/2+z) 0 := by fun_prop
    exact (differentiable_riemannXi.differentiableAt.comp 0 hc).div_const _
  have hFe : ∀ z, F (-z)=F z := by
    intro z
    unfold F
    congr 1
    rw [← riemannXi_one_sub (1/2+z)]
    congr 1
    ring
  have hfact : ∀ z, F z = Complex.exp (0+B*z)*(Pcan (1/2+z)/Pcan (1/2)) := by
    intro z
    unfold F
    rw [h (1/2+z),h (1/2),mul_div_mul_comm,← Complex.exp_sub]
    congr 2 <;> ring
  have hprod := ATK.N6PairIndex.centered_from_involution rho reflect reflect_involutive
    reflect_rho rho_im_nonzero rho_nonzero rho_ne_one rho_ne_half
    pos_rho_summable F Pcan 0 B canonical_hasProd Pcan_half_ne_zero hF hFe hfact z
  rw [Complex.exp_zero,one_mul] at hprod
  change riemannXi (1/2+z)/riemannXi (1/2) = _ at hprod
  rw [← hprod, mul_comm, div_mul_cancel₀ _ xi_half_ne_zero]



open scoped ComplexConjugate

theorem zeta_conjugate_order (p : ZM) :
    analyticOrderNatAt riemannZeta (conj (rho p)) =
      analyticOrderNatAt riemannZeta (rho p) :=
  ATK.N6ZetaConjugate.zeta_order_conjugate p.1.property.2.1 p.1.property.2.2

noncomputable def mirror (p : ZM) : ZM :=
  ⟨⟨ATK.ZetaSimetria.espelho p.1.val, ATK.ZetaSimetria.espelho_mem_Z p.1.property⟩,
    ⟨p.2.val, by
      change p.2.val < analyticOrderNatAt riemannZeta (conj (rho p))
      rw [zeta_conjugate_order p]
      exact p.2.isLt⟩⟩

theorem mirror_rho (p : ZM) : rho (mirror p) = conj (rho p) := rfl

theorem mirror_involutive : Function.Involutive mirror := by
  intro p
  have h : (mirror (mirror p)).1 = p.1 := by
    apply Subtype.ext
    exact ATK.ZetaSimetria.espelho_espelho _
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (fun x : ATK.ZetaSimetria.Z =>
    analyticOrderNatAt riemannZeta x.val) h)).mpr rfl)


theorem H0_coordinate_product (z : ℂ) :
    riemannXi (1/2+I*z) = riemannXi (1/2) *
      (∏' p : PosZM, (1-(z/centered p.val)^2)) := by
  rw [xi_centered_factor]
  congr 1
  apply tprod_congr
  intro p
  have hne : rho p.val - 1/2 ≠ 0 := sub_ne_zero.mpr (rho_ne_half p.val)
  have h : I*z/(rho p.val-1/2) = z/centered p.val := by
    unfold centered
    field_simp [hne,Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [h]

noncomputable def twist (p : ZM) : ZM := reflect (mirror p)

theorem twist_rho (p : ZM) : rho (twist p) = 1-conj (rho p) := by
  rw [twist,reflect_rho,mirror_rho]

theorem centered_twist (p : ZM) : centered (twist p) = conj (centered p) := by
  unfold centered
  rw [twist_rho]
  have ht : conj (2:ℂ) = 2 := by exact map_ofNat _ _
  simp [map_mul,map_sub,Complex.conj_I,ht]
  ring

theorem twist_preserves_height (p : ZM) : (rho (twist p)).im = (rho p).im := by
  rw [twist_rho]
  simp

theorem twist_involutive : Function.Involutive twist := by
  intro p
  have h : (twist (twist p)).1 = p.1 := by
    apply Subtype.ext
    change ATK.ZetaSimetria.tensao (ATK.ZetaSimetria.espelho
      (ATK.ZetaSimetria.tensao (ATK.ZetaSimetria.espelho p.1.val))) = p.1.val
    have ht := ATK.ZetaSimetria.torcao_torcao p.1.val
    simpa [ATK.ZetaSimetria.torcao, ATK.ZetaSimetria.tensao,ATK.ZetaSimetria.espelho] using ht
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (fun x : ATK.ZetaSimetria.Z =>
    analyticOrderNatAt riemannZeta x.val) h)).mpr rfl)

noncomputable def positiveTwist : PosZM ≃ PosZM := by
  let f : PosZM → PosZM := fun p => ⟨twist p.val,by rw [twist_preserves_height]; exact p.property⟩
  have hf : Function.Involutive f := by
    intro p
    apply Subtype.ext
    exact twist_involutive p.val
  exact ⟨f,f,hf,hf⟩

theorem positiveTwist_centered (p : PosZM) :
    centered (positiveTwist p).val = conj (centered p.val) := centered_twist p.val

theorem pos_centered_summable :
    Summable (fun p : PosZM => ‖(centered p.val)⁻¹‖^2) :=
  centered_summable.comp_injective Subtype.val_injective

end ATK.N6HistoricalCentered
#print axioms ATK.N6HistoricalCentered.centered_summable
#print axioms ATK.N6HistoricalCentered.centered_nonzero
#print axioms ATK.N6HistoricalCentered.centered_strip

#print axioms ATK.N6HistoricalCentered.reflect_involutive
#print axioms ATK.N6HistoricalCentered.pairEquiv
#print axioms ATK.N6HistoricalCentered.pos_rho_summable
#print axioms ATK.N6HistoricalCentered.canonical_hasProd

#print axioms ATK.N6HistoricalCentered.xi_half_ne_zero
#print axioms ATK.N6HistoricalCentered.Pcan_half_ne_zero
#print axioms ATK.N6HistoricalCentered.xi_centered_factor

#print axioms ATK.N6HistoricalCentered.zeta_conjugate_order
#print axioms ATK.N6HistoricalCentered.mirror_involutive

#print axioms ATK.N6HistoricalCentered.H0_coordinate_product
#print axioms ATK.N6HistoricalCentered.centered_twist
#print axioms ATK.N6HistoricalCentered.twist_involutive
#print axioms ATK.N6HistoricalCentered.positiveTwist_centered
#print axioms ATK.N6HistoricalCentered.pos_centered_summable
