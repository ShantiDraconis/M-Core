import ATK.D256Tail.BreakpointPartition

open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail

theorem contracted_telescoped (h k m : ℕ) (hh : 0<h) (hk : 0<k) :
    separatedTail h k (h*k) m =
      ((h:ℝ)*k)*momentPrimitive 2 m 1 -
      jumpC h k (h*k-1)*momentPrimitive 1 m 1 +
      jumpD h k (h*k-1)*momentPrimitive 0 m 1 +
      ∑ i ∈ (Finset.range (h*k-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
        ((jumpC h k (i+1)-jumpC h k i)*momentPrimitive 1 m (((i+1:ℕ):ℝ)/(h*k)) -
         (jumpD h k (i+1)-jumpD h k i)*momentPrimitive 0 m (((i+1:ℕ):ℝ)/(h*k))) := by
  have hp : 0<h*k := Nat.mul_pos hh hk
  let n := h*k-1
  have hn : n+1=h*k := by omega
  have hp' : (0:ℝ)<(h:ℝ)*k := by positivity
  let F (e i : ℕ) := momentPrimitive e m ((i:ℝ)/(h*k))
  have f0 (e : ℕ) : F e 0 = 0 := by
    unfold F momentPrimitive
    simp [pow_succ]
  have f1 (e : ℕ) : F e (n+1) = momentPrimitive e m 1 := by
    rw [hn]
    simp [F,hp'.ne']
  rw [contracted_partition h k m hh hk]
  change (∑ i ∈ Finset.range (h*k), (((h:ℝ)*k)*(F 2 (i+1)-F 2 i) -
    jumpC h k i*(F 1 (i+1)-F 1 i) + jumpD h k i*(F 0 (i+1)-F 0 i))) = _
  rw [←hn,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_range_sub,
    telescope_jumps,telescope_jumps,f0,f0,f0,f1,f1,f1]
  simp only [Nat.add_sub_cancel]
  change _ = ((h:ℝ)*k)*momentPrimitive 2 m 1 - jumpC h k n*momentPrimitive 1 m 1 +
      jumpD h k n*momentPrimitive 0 m 1 +
      ∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1),
        ((jumpC h k (i+1)-jumpC h k i)*F 1 (i+1) -
        (jumpD h k (i+1)-jumpD h k i)*F 0 (i+1))
  rw [←jump_sum_filter h k n (F 1) (F 0)]
  rw [Finset.sum_sub_distrib]
  ring

noncomputable def prefixL (n : ℕ) : ℝ := Real.log (n:ℝ)
noncomputable def prefixR (n : ℕ) : ℝ := 1/(n:ℝ)

theorem prefix_single_cell (h k n : ℕ) (hh : 0<h) (hk : 0<k) :
    (∫ u in (n:ℝ)/(h*k)..((n+1:ℕ):ℝ)/(h*k), profile h k (h*k) u/u^2) =
      1 - jumpC h k n*(prefixL (n+1)-prefixL n)
        - ((h:ℝ)*k)*jumpD h k n*(prefixR (n+1)-prefixR n) := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hp : (0:ℝ)<(h:ℝ)*k := mul_pos hh' hk'
  have hab : (n:ℝ)/(h*k) ≤ ((n+1:ℕ):ℝ)/(h*k) := by
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    linarith
  have he : (∫ u in (n:ℝ)/(h*k)..((n+1:ℕ):ℝ)/(h*k), profile h k (h*k) u/u^2) =
      ∫ u in (n:ℝ)/(h*k)..((n+1:ℕ):ℝ)/(h*k),
       (((k:ℝ)*u-((n/h:ℕ):ℝ))*((h:ℝ)*u-((n/k:ℕ):ℝ)))/u^2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hab] at hu
    have hf := normalized_unit_floors h k n hh hk u hu
    dsimp only
    rw [profile_cell h k (n/h) (n/k) hh hk u hf.1 hf.2.1 hf.2.2.1 hf.2.2.2]
  rw [he]
  by_cases hn : n = 0
  · subst n
    have ee : (∫ u in ((0:ℕ):ℝ)/(h*k)..((0+1:ℕ):ℝ)/(h*k),
       (((k:ℝ)*u-((0/h:ℕ):ℝ))*((h:ℝ)*u-((0/k:ℕ):ℝ)))/u^2) =
       ∫ _ in (0:ℝ)..1/(h*k), (h:ℝ)*k := by
      simp only [Nat.cast_zero,zero_div,Nat.zero_add,Nat.cast_one,Nat.zero_div,sub_zero]
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      rw [Set.uIoo_of_le (by positivity)] at hu
      have hu0 := hu.1.ne'
      field_simp
      <;> ring
    rw [ee,intervalIntegral.integral_const]
    simp [jumpC,jumpD,smul_eq_mul]
    field_simp
  · have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have ha : 0 < (n:ℝ)/(h*k) := div_pos hn' hp
    have ee : (fun u : ℝ => (((k:ℝ)*u-((n/h:ℕ):ℝ))*((h:ℝ)*u-((n/k:ℕ):ℝ)))/u^2) =
       fun u => (u/(1/(k:ℝ))-((n/h:ℕ):ℝ))*(u/(1/(h:ℝ))-((n/k:ℕ):ℝ))/u^2 := by
      funext u
      simp
      ring
    rw [ee,ATK.GramDois.integral_pedaco (by positivity) (by positivity) ha hab]
    have el : (((n+1:ℕ):ℝ)/(h*k))/((n:ℝ)/(h*k)) = ((n+1:ℕ):ℝ)/(n:ℝ) := by
      field_simp
    rw [el,Real.log_div (by positivity) hn'.ne']
    unfold jumpC jumpD prefixL prefixR
    push_cast
    field_simp
    <;> ring

theorem prefix_telescoped (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    (∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2) =
      (2*(h:ℝ)*k) - jumpC h k (2*(h*k)-1)*prefixL (2*(h*k))
      - ((h:ℝ)*k)*jumpD h k (2*(h*k)-1)*prefixR (2*(h*k)) +
      ∑ i ∈ (Finset.range (2*(h*k)-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
        ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)+
          ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*prefixR (i+1)) := by
  have hp : 0<h*k := Nat.mul_pos hh hk
  have hp' : (0:ℝ)<(h:ℝ)*k := by positivity
  let n := 2*(h*k)-1
  have hn : n+1=2*(h*k) := by omega
  let a : ℕ → ℝ := fun i => (i:ℝ)/(h*k)
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a (n+1) = 2 := by rw [hn]; dsimp [a]; push_cast; field_simp
  have ham (i : ℕ) : a i ≤ a (i+1) := by
    apply div_le_div_of_nonneg_right _ hp'.le
    push_cast
    linarith
  have hi := profile_integrable_Ioi h k (h*k) hh hk hp
  have hcell (i : ℕ) (hi' : i < n+1) :
    IntervalIntegrable (fun u => profile h k (h*k) u/u^2) volume (a i) (a (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ham i)]
    exact hi.mono_set (fun u hu => lt_of_le_of_lt (by dsimp [a]; positivity) hu.1)
  rw [←ha0,←ha1,←intervalIntegral.sum_integral_adjacent_intervals hcell]
  have e : (∑ i ∈ Finset.range (n+1), ∫ u in a i..a (i+1), profile h k (h*k) u/u^2) =
    ∑ i ∈ Finset.range (n+1), (1 - jumpC h k i*(prefixL (i+1)-prefixL i)
      - ((h:ℝ)*k)* (jumpD h k i*(prefixR (i+1)-prefixR i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (∫ u in a i..a (i+1), profile h k (h*k) u/u^2) = _ from prefix_single_cell h k i hh hk]
    ring
  rw [e,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,telescope_jumps,telescope_jumps]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,prefixL,Real.log_zero,Nat.cast_zero,
    prefixR,div_zero,mul_zero,sub_zero]
  have hfilter := jump_sum_filter h k n prefixL (fun i => -((h:ℝ)*k)*prefixR i)
  simp only [prefixL,prefixR] at hfilter
  have efilter : (∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1),
      ((jumpC h k (i+1)-jumpC h k i)*Real.log ((i+1:ℕ):ℝ)+
        ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ)))) =
      ∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*Real.log ((i+1:ℕ):ℝ)+
        ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ))) := by
    convert hfilter.symm using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  rw [ha1]
  change _ = 2*(h:ℝ)*k - jumpC h k n*Real.log ((2*(h*k):ℕ):ℝ)
    - (h:ℝ)*k*jumpD h k n*(1/((2*(h*k):ℕ):ℝ)) + _
  rw [←hn]
  simp only [Nat.add_sub_cancel]
  rw [efilter,Finset.sum_add_distrib]
  have esum : (∑ i ∈ Finset.range n, ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ))) =
    ((h:ℝ)*k)*(∑ i ∈ Finset.range n, (jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [esum]
  have en : ((n+1:ℕ):ℝ)=2*(h:ℝ)*k := by rw [hn]; push_cast; ring
  rw [en]
  ring

#print axioms prefix_telescoped
#print axioms contracted_telescoped
#print axioms prefix_single_cell
end ATK.D256Tail
