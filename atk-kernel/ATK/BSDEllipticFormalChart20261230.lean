import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.EraseLead
import ATK.BSDEllipticDivisionLeading20261230

open PowerSeries
namespace ATK.BSDEllipticFormalChart
variable {K : Type*} [Field K] (W : WeierstrassCurve K)

noncomputable def step (s : PowerSeries K) : PowerSeries K :=
  X^3 + C W.a₁ * X * s + C W.a₂ * X^2*s +
  C W.a₃*s^2 + C W.a₄*X*s^2 + C W.a₆*s^3

theorem step_sub (s u : PowerSeries K) :
    step W s - step W u = (s-u) *
      (C W.a₁*X + C W.a₂*X^2 + C W.a₃*(s+u) +
        C W.a₄*X*(s+u) + C W.a₆*(s^2+s*u+u^2)) := by
  unfold step
  ring

theorem step_congr {s u : PowerSeries K} {n : ℕ}
    (h : (X : PowerSeries K)^n ∣ s-u) :
    (X : PowerSeries K)^n ∣ step W s-step W u := by
  rw [step_sub]
  exact dvd_mul_of_dvd_left h _

theorem step_dvd_X3 {s : PowerSeries K} (h : (X : PowerSeries K)^3 ∣ s) :
    (X : PowerSeries K)^3 ∣ step W s := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨1+C W.a₁*X*u+C W.a₂*X^2*u+
     C W.a₃*X^3*u^2+C W.a₄*X^4*u^2+C W.a₆*X^6*u^3, ?_⟩
  unfold step
  ring

theorem step_contract {s u : PowerSeries K} {n : ℕ}
    (hs : (X : PowerSeries K) ∣ s) (hu : (X : PowerSeries K) ∣ u)
    (h : (X : PowerSeries K)^n ∣ s-u) :
    (X : PowerSeries K)^(n+1) ∣ step W s-step W u := by
  rw [step_sub, pow_succ]
  apply mul_dvd_mul h
  obtain ⟨v,rfl⟩ := hs
  obtain ⟨w,rfl⟩ := hu
  refine ⟨C W.a₁+C W.a₂*X+C W.a₃*(v+w)+
      C W.a₄*X*(v+w)+C W.a₆*X*(v^2+v*w+w^2), ?_⟩
  ring

noncomputable def chartIter : ℕ → PowerSeries K
  | 0 => 0
  | n+1 => step W (chartIter n)

theorem chartIter_X3 (n : ℕ) :
    (X : PowerSeries K)^3 ∣ chartIter W n := by
  induction n with
  | zero => simp [chartIter]
  | succ n ih => exact step_dvd_X3 W ih

theorem chartIter_X (n : ℕ) :
    (X : PowerSeries K) ∣ chartIter W n := by
  exact dvd_trans (by exact dvd_pow_self X (by decide : 3 ≠ 0)) (chartIter_X3 W n)

theorem chartIter_successive (n : ℕ) :
    (X : PowerSeries K)^n ∣ chartIter W (n+1)-chartIter W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact step_contract W (chartIter_X W (n+1)) (chartIter_X W n) ih

theorem chartIter_diff {m n : ℕ} (hmn : m ≤ n) :
    (X : PowerSeries K)^m ∣ chartIter W n-chartIter W m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := dvd_trans (pow_dvd_pow X hn) (chartIter_successive W n)
    have hsum := dvd_add h ih
    convert hsum using 1 <;> ring

/-- The coefficients stabilize exactly; the full series retains all coefficients. -/
noncomputable def chartSeries : PowerSeries K :=
  PowerSeries.mk fun k => coeff k (chartIter W (k+1))

theorem chartSeries_approx (n : ℕ) :
    (X : PowerSeries K)^n ∣ chartSeries W-chartIter W n := by
  rw [X_pow_dvd_iff]
  intro k hk
  have h := (X_pow_dvd_iff.mp (chartIter_diff W (show k+1 ≤ n by omega))) k (by omega)
  simp [chartSeries] at h ⊢
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

theorem chartSeries_fixed : chartSeries W = step W (chartSeries W) := by
  apply sub_eq_zero.mp
  apply (PowerSeries.forall_coeff_eq_zero _).mp
  intro k
  have h₁ := chartSeries_approx W (k+1)
  have h₂ := step_congr W h₁
  have h₃ := chartSeries_approx W (k+2)
  have h₄ : (X : PowerSeries K)^(k+1) ∣ chartSeries W-chartIter W (k+2) :=
    dvd_trans (pow_dvd_pow X (by omega)) h₃
  have h₅ : (X : PowerSeries K)^(k+1) ∣
      chartSeries W-step W (chartSeries W) := by
    have h := dvd_sub h₄ h₂
    convert h using 1
    change chartSeries W - step W (chartSeries W) =
      chartSeries W - step W (chartIter W (k+1)) -
      (step W (chartSeries W)-step W (chartIter W (k+1)))
    ring
  exact X_pow_dvd_iff.mp h₅ k (by omega)

theorem chartSeries_X3 : (X : PowerSeries K)^3 ∣ chartSeries W := by
  have h := dvd_add (chartSeries_approx W 3) (chartIter_X3 W 3)
  simpa only [sub_add_cancel] using h

theorem chartSeries_exact_head :
    ∃ r : PowerSeries K, chartSeries W = X^3+X^4*r := by
  obtain ⟨u, hu⟩ := chartSeries_X3 W
  refine ⟨C W.a₁*u+C W.a₂*X*u+C W.a₃*X^2*u^2+
      C W.a₄*X^3*u^2+C W.a₆*X^5*u^3, ?_⟩
  conv_lhs => rw [chartSeries_fixed W]
  rw [step, hu]
  ring

theorem chartSeries_projective :
    (W.map (C : K →+* PowerSeries K)).toProjective.Equation
      ![-X,1,-chartSeries W] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp [WeierstrassCurve.map] 
  have h := chartSeries_fixed W
  unfold step at h
  linear_combination -h

theorem chart_coeff_three : coeff 3 (chartSeries W) = 1 := by
  obtain ⟨r, hr⟩ := chartSeries_exact_head W
  rw [hr, map_add, coeff_X_pow_self]
  have h : coeff 3 ((X : PowerSeries K)^4*r) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) 3 (by decide)
  rw [h, add_zero]

open HahnSeries in
theorem chart_laurent_head :
    (ofPowerSeries ℤ K (chartSeries W)).orderTop = (3 : WithTop ℤ) ∧
    (ofPowerSeries ℤ K (chartSeries W)).leadingCoeff = 1 := by
  have hc : (ofPowerSeries ℤ K (chartSeries W)).coeff 3 = 1 := by
    change ((chartSeries W : PowerSeries K) : LaurentSeries K).coeff 3 = 1
    rw [PowerSeries.coeff_coe]
    norm_num [chart_coeff_three W]
  have hl : (3 : WithTop ℤ) ≤ (ofPowerSeries ℤ K (chartSeries W)).orderTop := by
    rw [le_orderTop_iff_forall]
    intro j hj
    change ((chartSeries W : PowerSeries K) : LaurentSeries K).coeff j = 0
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    · apply X_pow_dvd_iff.mp (chartSeries_X3 W)
      have hh : j < 3 := WithTop.coe_lt_coe.mp hj
      omega
  have he : (ofPowerSeries ℤ K (chartSeries W)).orderTop = (3 : WithTop ℤ) :=
    le_antisymm (orderTop_le_of_coeff_ne_zero (hc ▸ one_ne_zero)) hl
  refine ⟨he, ?_⟩
  rw [HahnSeries.leadingCoeff, he]
  exact hc

open HahnSeries in
noncomputable def chartX : LaurentSeries K :=
  (single (1 : ℤ) (1 : K)) / ofPowerSeries ℤ K (chartSeries W)

open HahnSeries in
noncomputable def chartY : LaurentSeries K :=
  -(ofPowerSeries ℤ K (chartSeries W))⁻¹

open HahnSeries in
theorem chart_coordinates_heads :
    (chartX W).order = -2 ∧ (chartX W).leadingCoeff = 1 ∧
    (chartY W).order = -3 ∧ (chartY W).leadingCoeff = -1 := by
  let s := ofPowerSeries ℤ K (chartSeries W)
  obtain ⟨ho, hc⟩ := chart_laurent_head W
  have hsn : s ≠ 0 := leadingCoeff_ne_zero.mp (by simpa only [s, hc] using (one_ne_zero : (1:K) ≠ 0))
  have hsorder : s.order = 3 := by
    have := order_eq_orderTop_of_ne_zero hsn
    change (s.order : WithTop ℤ) = s.orderTop at this
    rw [show s.orderTop = 3 from ho] at this
    exact WithTop.coe_inj.mp this
  have hsCoeff : s.leadingCoeff = 1 := hc
  have hx : chartX W * s = single (1 : ℤ) (1 : K) := by
    dsimp [chartX,s]
    exact div_mul_cancel₀ _ hsn
  have hy : chartY W * s = -1 := by
    dsimp [chartY,s]
    rw [neg_mul, inv_mul_cancel₀ hsn]
  have hxn : chartX W ≠ 0 := by
    intro h
    rw [h, zero_mul] at hx
    exact (by simpa using (one_ne_zero : (1 : K) ≠ 0) : (single (1 : ℤ) (1 : K)) ≠ 0) hx.symm
  have hyn : chartY W ≠ 0 := by
    intro h
    rw [h, zero_mul] at hy
    exact (neg_ne_zero.mpr one_ne_zero) hy.symm
  have hxl := congrArg leadingCoeff hx
  have hyl := congrArg leadingCoeff hy
  rw [leadingCoeff_mul, hsCoeff, mul_one, leadingCoeff_of_single] at hxl
  rw [leadingCoeff_mul, hsCoeff, mul_one, leadingCoeff_neg, leadingCoeff_one] at hyl
  have hxo := congrArg HahnSeries.order hx
  have hyo := congrArg HahnSeries.order hy
  rw [order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hxn)
      (leadingCoeff_ne_zero.mpr hsn)), hsorder, order_single one_ne_zero] at hxo
  rw [order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hyn)
      (leadingCoeff_ne_zero.mpr hsn)), hsorder, HahnSeries.order_neg, HahnSeries.order_one] at hyo
  exact ⟨by omega,hxl,by omega,hyl⟩

open HahnSeries in
theorem chart_affine_equation :
    (W.map (HahnSeries.C : K →+* LaurentSeries K)).toAffine.Equation
      (chartX W) (chartY W) := by
  have hs := congrArg (ofPowerSeries ℤ K) (chartSeries_fixed W)
  unfold step at hs
  simp only [map_add, map_mul, map_pow, ofPowerSeries_X, ofPowerSeries_C] at hs
  let s := ofPowerSeries ℤ K (chartSeries W)
  have hsn : s ≠ 0 := leadingCoeff_ne_zero.mp
    (by simpa only [s, (chart_laurent_head W).2] using (one_ne_zero : (1:K) ≠ 0))
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map, WeierstrassCurve.toAffine, chartX, chartY]
  change (-s⁻¹)^2 + HahnSeries.C W.a₁ * (single 1 1 / s) * (-s⁻¹) +
    HahnSeries.C W.a₃ * (-s⁻¹) =
    (single 1 1 / s)^3 + HahnSeries.C W.a₂ * (single 1 1 / s)^2 +
      HahnSeries.C W.a₄ * (single 1 1 / s) + HahnSeries.C W.a₆
  field_simp
  linear_combination hs

open HahnSeries in
theorem chart_parameter_exact :
    -(chartX W)/(chartY W) = single 1 1 := by
  have hsn : ofPowerSeries ℤ K (chartSeries W) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by simpa only [(chart_laurent_head W).2] using (one_ne_zero : (1:K) ≠ 0))
  dsimp [chartX,chartY]
  field_simp

open HahnSeries in
theorem chart_eval_head (p : Polynomial K) (hp : p ≠ 0) :
    (p.eval₂ HahnSeries.C (chartX W)).orderTop =
      ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) ∧
    (p.eval₂ HahnSeries.C (chartX W)).leadingCoeff = p.leadingCoeff := by
  classical
  have hx := chart_coordinates_heads W
  have hxn : chartX W ≠ 0 := leadingCoeff_ne_zero.mp (hx.2.1 ▸ one_ne_zero)
  have hpow (d : ℕ) : ((chartX W)^d).leadingCoeff = 1 := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, leadingCoeff_mul, ih,hx.2.1,mul_one]
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    let d := p.natDegree
    let c := p.leadingCoeff
    let h : LaurentSeries K := HahnSeries.C c * (chartX W)^d
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hhn : h ≠ 0 := mul_ne_zero (HahnSeries.C_ne_zero hc) (pow_ne_zero _ hxn)
    have horder : h.order = -2 * (d : ℤ) := by
      dsimp [h]
      rw [order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr (HahnSeries.C_ne_zero hc))
        (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hxn))), HahnSeries.order_C, HahnSeries.order_pow,hx.1]
      simp [nsmul_eq_mul] <;> ring
      try ring
    have htop : h.orderTop = ((-2 * (d : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← order_eq_orderTop_of_ne_zero hhn,horder]
    have hl : h.leadingCoeff = c := by
      simp only [h, leadingCoeff_mul, HahnSeries.C_apply, leadingCoeff_of_single, hpow, mul_one]
    have he : p.eval₂ HahnSeries.C (chartX W) =
        p.eraseLead.eval₂ HahnSeries.C (chartX W) + h := by
      conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow p]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [he]
    by_cases ht : p.eraseLead = 0
    · simp [ht, htop, hl, d, c, hn]
    · have hdeg : p.eraseLead.natDegree < p.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff ht).mpr (Polynomial.degree_eraseLead_lt hp)
      obtain ⟨ho,_⟩ := ih p.eraseLead.natDegree (hn ▸ hdeg) p.eraseLead ht rfl
      have hh : h.orderTop < (p.eraseLead.eval₂ HahnSeries.C (chartX W)).orderTop := by
        rw [htop,ho,WithTop.coe_lt_coe]
        dsimp [d]
        exact (by omega)
      rw [orderTop_add_eq_right hh, leadingCoeff_add_eq_right hh, htop,hl]
      simp [d,c,hn]

open HahnSeries in
theorem chart_division_square_head [CharZero K] (n : ℤ) (hn : n ≠ 0) :
    ((W.ΨSq n).eval₂ HahnSeries.C (chartX W)).orderTop =
      ((-2 * ((n.natAbs^2-1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
    ((W.ΨSq n).eval₂ HahnSeries.C (chartX W)).leadingCoeff = (n : K)^2 := by
  have h : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  simpa only [W.natDegree_ΨSq h, W.leadingCoeff_ΨSq h] using
    chart_eval_head W (W.ΨSq n) (W.ΨSq_ne_zero h)

open HahnSeries in
theorem chart_division_phi_head (n : ℤ) :
    ((W.Φ n).eval₂ HahnSeries.C (chartX W)).orderTop =
      ((-2 * ((n.natAbs^2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
    ((W.Φ n).eval₂ HahnSeries.C (chartX W)).leadingCoeff = 1 := by
  simpa only [W.natDegree_Φ, W.leadingCoeff_Φ] using
    chart_eval_head W (W.Φ n) (W.Φ_ne_zero n)

open HahnSeries in
noncomputable def chartEval : W.toAffine.CoordinateRing →+* LaurentSeries K :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom HahnSeries.C (chartX W)) (chartY W) (by
    rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
    exact chart_affine_equation W)

open HahnSeries in
theorem chartEval_mk (p : Polynomial (Polynomial K)) :
    chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine p) =
      p.eval₂ (Polynomial.eval₂RingHom HahnSeries.C (chartX W)) (chartY W) := by
  rw [chartEval, AdjoinRoot.lift_mk]

open HahnSeries in
theorem chartEval_psi_normalized (n : ℤ) :
    chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n)) =
      chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.Ψ n)) := by
  rw [WeierstrassCurve.Affine.CoordinateRing.mk_ψ]

open HahnSeries in
theorem chartEval_psi_square (n : ℤ) :
    chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ n))^2 =
      (W.ΨSq n).eval₂ HahnSeries.C (chartX W) := by
  rw [chartEval_psi_normalized, ← map_pow, WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq,
    chartEval_mk, Polynomial.eval₂_C]
  rfl

open HahnSeries in
theorem chartEval_phi (n : ℤ) :
    chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.φ n)) =
      (W.Φ n).eval₂ HahnSeries.C (chartX W) := by
  rw [WeierstrassCurve.Affine.CoordinateRing.mk_φ, chartEval_mk, Polynomial.eval₂_C]
  rfl

open HahnSeries in
theorem chartEval_psi_two_head [CharZero K] :
    (chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine W.ψ₂)).orderTop =
      (-3 : WithTop ℤ) ∧
    (chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine W.ψ₂)).leadingCoeff = -2 := by
  rw [chartEval_mk, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.coe_eval₂RingHom]
  let p : Polynomial K := Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃
  let z : LaurentSeries K := HahnSeries.C (2 : K) * chartY W
  have hpdeg : p.natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · have h := Polynomial.natDegree_C_mul_X_pow_le W.a₁ 1
      simpa using h
    · simp
  have hy := chart_coordinates_heads W
  have hyn : chartY W ≠ 0 := leadingCoeff_ne_zero.mp (hy.2.2.2 ▸ neg_ne_zero.mpr one_ne_zero)
  have hzn : z ≠ 0 := mul_ne_zero (HahnSeries.C_ne_zero (by norm_num)) hyn
  have hzo : z.orderTop = (-3 : WithTop ℤ) := by
    rw [← order_eq_orderTop_of_ne_zero hzn]
    dsimp [z]
    rw [order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr (HahnSeries.C_ne_zero (by norm_num)))
      (leadingCoeff_ne_zero.mpr hyn)), HahnSeries.order_C, hy.2.2.1,zero_add]
    rfl
  have hzl : z.leadingCoeff = -2 := by
    simp only [z, leadingCoeff_mul,HahnSeries.C_apply,leadingCoeff_of_single, hy.2.2.2]
    ring
  have hlt : z.orderTop < (p.eval₂ HahnSeries.C (chartX W)).orderTop := by
    rw [hzo]
    by_cases h : p = 0
    · simpa [h] using (WithTop.coe_lt_top (-3 : ℤ))
    · rw [(chart_eval_head W p h).1]
      change ((-3:ℤ):WithTop ℤ) < _
      rw [WithTop.coe_lt_coe]
      omega
  have hh : (z+p.eval₂ HahnSeries.C (chartX W)).orderTop = -3 ∧
    (z+p.eval₂ HahnSeries.C (chartX W)).leadingCoeff = -2 := by
    rw [orderTop_add_eq_left hlt, leadingCoeff_add_eq_left hlt, hzo,hzl]
    exact ⟨rfl,rfl⟩
  simpa [z,p,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X] using hh

open HahnSeries in
theorem chartEval_psi_head [CharZero K] (n : ℕ) (hn : 0 < n) :
    (chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ (n : ℤ)))).orderTop =
      ((-((n^2-1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
    (chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ (n : ℤ)))).leadingCoeff =
      (if Even n then -(n : K) else (n : K)) := by
  have hc : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  obtain ⟨hop, hlp⟩ := chart_eval_head W (W.preΨ' n) (W.preΨ'_ne_zero hc)
  rw [W.natDegree_preΨ' hc] at hop
  rw [W.leadingCoeff_preΨ' hc] at hlp
  have hw := ATK.BSDEllipticDivisionLeading.prePsi_weight n hn
  rw [chartEval_psi_normalized, W.Ψ_ofNat, map_mul,map_mul]
  have hp : chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
      (Polynomial.C (W.preΨ' n))) = (W.preΨ' n).eval₂ HahnSeries.C (chartX W) := by
    rw [chartEval_mk,Polynomial.eval₂_C]
    rfl
  rw [hp]
  by_cases he : Even n
  · rw [if_pos he,if_pos he] at *
    obtain ⟨ho2,hl2⟩ := chartEval_psi_two_head W
    rw [orderTop_mul, hop,ho2,leadingCoeff_mul, hlp,hl2]
    constructor
    · change (↑(-2 * (↑((n^2-4)/2 : ℕ) : ℤ)) : WithTop ℤ) + (↑(-3:ℤ)) =
          ↑(-(↑(n^2-1 : ℕ) : ℤ))
      rw [← WithTop.coe_add, WithTop.coe_inj]
      omega
    · rw [Nat.cast_div_charZero (even_iff_two_dvd.mp he)]
      ring
  · rw [if_neg he,if_neg he] at *
    simp only [map_one,mul_one]
    rw [hop,hlp]
    constructor
    · rw [WithTop.coe_inj]
      omega
    · rfl

open HahnSeries in
theorem exact_laurent_tail (f : LaurentSeries K) (m : ℤ) (c : K)
    (ho : f.orderTop = (m : WithTop ℤ)) (hc : f.leadingCoeff = c) :
    ∃ r : LaurentSeries K, f = single m c + r ∧ (m : WithTop ℤ) < r.orderTop := by
  let r := f-single m c
  have hf : f ≠ 0 := orderTop_ne_top.mp (ho ▸ WithTop.coe_ne_top)
  have hm : f.order = m := by
    have h := order_eq_orderTop_of_ne_zero hf
    rw [ho] at h
    exact WithTop.coe_inj.mp h
  refine ⟨r,by dsimp [r]; abel,?_⟩
  by_cases hr : r = 0
  · rw [hr,orderTop_zero]
    exact WithTop.coe_lt_top _
  · have h : f = r + single f.order f.leadingCoeff := by
      rw [hm,hc]
      dsimp [r]
      abel
    have ht := order_lt_order_of_eq_add_single h hr
    rw [hm] at ht
    rw [← order_eq_orderTop_of_ne_zero hr]
    exact WithTop.coe_lt_coe.mpr ht

open HahnSeries in
theorem chart_psi_exact_laurent [CharZero K] (n : ℕ) (hn : 0 < n) :
    ∃ r : LaurentSeries K,
      chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ (n : ℤ))) =
        single (-((n^2-1 : ℕ) : ℤ)) (if Even n then -(n : K) else (n : K)) + r ∧
      ((-((n^2-1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) < r.orderTop := by
  obtain ⟨ho,hc⟩ := chartEval_psi_head W n hn
  exact exact_laurent_tail _ _ _ ho hc

open HahnSeries in
theorem chart_phi_exact_laurent (n : ℤ) :
    ∃ r : LaurentSeries K,
      chartEval W (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.φ n)) =
        single (-2*((n.natAbs^2 : ℕ) : ℤ)) 1 + r ∧
      ((-2 *((n.natAbs^2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) < r.orderTop := by
  rw [chartEval_phi]
  obtain ⟨ho,hc⟩ := chart_division_phi_head W n
  exact exact_laurent_tail _ _ _ ho hc

#print axioms exact_laurent_tail
#print axioms chart_psi_exact_laurent
#print axioms chart_phi_exact_laurent
#print axioms chartEval_psi_head
#print axioms chartEval_psi_two_head
#print axioms chartEval_mk
#print axioms chartEval_psi_normalized
#print axioms chartEval_psi_square
#print axioms chartEval_phi
#print axioms chart_eval_head
#print axioms chart_division_square_head
#print axioms chart_division_phi_head
#print axioms chart_affine_equation
#print axioms chart_parameter_exact
#print axioms chart_coeff_three
#print axioms chart_laurent_head
#print axioms chart_coordinates_heads
#print axioms chartSeries_fixed
#print axioms chartSeries_exact_head
#print axioms chartSeries_projective

end ATK.BSDEllipticFormalChart
