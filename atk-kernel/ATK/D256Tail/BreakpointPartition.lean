import ATK.D256Tail.BreakpointMoments
import ATK.D256Tail.GramApproximation

open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail

theorem unit_floor_bounds (n h : ℕ) (hh : 0<h) (t : ℝ)
    (ht : (n:ℝ) ≤ t) (ht' : t < (n:ℝ)+1) :
    ((n/h:ℕ):ℝ) ≤ t/h ∧ t/h < ((n/h:ℕ):ℝ)+1 := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have ha : ((n/h:ℕ):ℝ)*(h:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n h
  have hb : (n:ℝ)+1 ≤ (((n/h:ℕ):ℝ)+1)*h := by
    exact_mod_cast (show n.succ ≤ (n/h+1)*h by simpa [Nat.mul_comm] using Nat.succ_le_of_lt (Nat.lt_mul_div_succ n hh))
  constructor
  · exact (le_div_iff₀ hh').2 (ha.trans ht)
  · exact (div_lt_iff₀ hh').2 (ht'.trans_le hb)

theorem normalized_unit_floors (h k n : ℕ) (hh : 0<h) (hk : 0<k)
    (u : ℝ) (hu : u ∈ Ioo ((n:ℝ)/(h*k)) (((n+1:ℕ):ℝ)/(h*k))) :
    ((n/h:ℕ):ℝ) ≤ (k:ℝ)*u ∧ (k:ℝ)*u < ((n/h:ℕ):ℝ)+1 ∧
      ((n/k:ℕ):ℝ) ≤ (h:ℝ)*u ∧ (h:ℝ)*u < ((n/k:ℕ):ℝ)+1 := by
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hp : (0:ℝ)<(h:ℝ)*k := mul_pos hh' hk'
  have ha : (n:ℝ) ≤ ((h:ℝ)*k)*u := by
    have e := (div_lt_iff₀ hp).1 hu.1
    linarith only [e]
  have hb : ((h:ℝ)*k)*u < (n:ℝ)+1 := by
    have e := (lt_div_iff₀ hp).1 hu.2
    push_cast at e
    linarith only [e]
  have a := unit_floor_bounds n h hh _ ha hb
  have b := unit_floor_bounds n k hk _ ha hb
  rw [show ((h:ℝ)*k*u)/h = (k:ℝ)*u by field_simp,
      ] at a
  rw [show ((h:ℝ)*k*u)/k = (h:ℝ)*u by field_simp] at b
  exact ⟨a.1,a.2,b.1,b.2⟩

theorem floor_increment (n h : ℕ) :
    (((n+1)/h:ℕ):ℝ)-((n/h:ℕ):ℝ) = if h∣n+1 then 1 else 0 := by
  rw [Nat.succ_div]
  split <;> push_cast <;> ring

noncomputable def jumpC (h k n : ℕ) : ℝ :=
    (h:ℝ)*((n/h:ℕ):ℝ)+(k:ℝ)*((n/k:ℕ):ℝ)
noncomputable def jumpD (h k n : ℕ) : ℝ :=
    ((n/h:ℕ):ℝ)*((n/k:ℕ):ℝ)

theorem jumpC_increment (h k n : ℕ) :
    jumpC h k (n+1)-jumpC h k n =
    (h:ℝ)*(if h∣n+1 then 1 else 0)+(k:ℝ)*(if k∣n+1 then 1 else 0) := by
  unfold jumpC
  rw [←floor_increment n h,←floor_increment n k]
  ring

theorem jumpD_increment (h k n : ℕ) :
    jumpD h k (n+1)-jumpD h k n =
    ((n/h:ℕ):ℝ)*(if k∣n+1 then 1 else 0)+((n/k:ℕ):ℝ)*(if h∣n+1 then 1 else 0)+
    (if h∣n+1 then 1 else 0)*(if k∣n+1 then 1 else 0) := by
  unfold jumpD
  rw [←floor_increment n h,←floor_increment n k]
  ring

theorem jump_sum_filter (h k n : ℕ) (F G : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*F (i+1)-
       (jumpD h k (i+1)-jumpD h k i)*G (i+1))) =
    ∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1),
       ((jumpC h k (i+1)-jumpC h k i)*F (i+1)-
       (jumpD h k (i+1)-jumpD h k i)*G (i+1)) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hd : h∣i+1 ∨ k∣i+1
  · simp [hd]
  · push Not at hd
    simp [hd.1,hd.2,jumpC_increment,jumpD_increment]

/-- Exact full common-period partition: a unit grid covers every breakpoint,
and the fixed-floor primitive on each open cell suffices for integration. -/
theorem contracted_partition (h k m : ℕ) (hh : 0<h) (hk : 0<k) :
    separatedTail h k (h*k) m =
    ∑ n ∈ Finset.range (h*k),
      (((h:ℝ)*k)*(momentPrimitive 2 m (((n+1:ℕ):ℝ)/(h*k)) - momentPrimitive 2 m ((n:ℝ)/(h*k)))
      - jumpC h k n*(momentPrimitive 1 m (((n+1:ℕ):ℝ)/(h*k)) - momentPrimitive 1 m ((n:ℝ)/(h*k)))
      + jumpD h k n*(momentPrimitive 0 m (((n+1:ℕ):ℝ)/(h*k)) - momentPrimitive 0 m ((n:ℝ)/(h*k)))) := by
  have hp : (0:ℝ)<(h:ℝ)*k := by positivity
  let a : ℕ → ℝ := fun n => (n:ℝ)/(h*k)
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a (h*k) = 1 := by simp [a, hp.ne']
  have ham (n : ℕ) : a n ≤ a (n+1) := by
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    linarith
  have hint : IntervalIntegrable (fun u => profile h k (h*k) u*contractedPoly m u) volume 0 1 :=
    (profile_integrable h k (h*k)).mul_continuousOn (by unfold contractedPoly; fun_prop)
  have hcell (n : ℕ) (hn : n < h*k) :
    IntervalIntegrable (fun u => profile h k (h*k) u*contractedPoly m u) volume (a n) (a (n+1)) := by
      apply hint.mono_set
      rw [Set.uIcc_of_le (ham n),Set.uIcc_of_le zero_le_one]
      apply Set.Icc_subset_Icc
      · dsimp [a]; positivity
      · rw [←ha1]
        apply div_le_div_of_nonneg_right _ hp.le
        exact_mod_cast Nat.succ_le_of_lt hn
  rw [contracted_tail_integral,←ha0,←ha1,←intervalIntegral.sum_integral_adjacent_intervals hcell]
  apply Finset.sum_congr rfl
  intro n hn
  exact contracted_profile_cell h k (n/h) (n/k) m hh hk _ _ (ham n)
    (fun u hu => normalized_unit_floors h k n hh hk u hu)

#print axioms unit_floor_bounds
#print axioms normalized_unit_floors
#print axioms floor_increment
#print axioms jump_sum_filter
#print axioms contracted_partition
end ATK.D256Tail
