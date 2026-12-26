import ATK.D256Tail.GroupedQuadFormula
open Finset MeasureTheory intervalIntegral
namespace ATK.D256Tail
set_option maxHeartbeats 0

theorem jumpD_increment_after (h k n : ℕ) :
    jumpD h k (n+1)-jumpD h k n =
    ((((n+1)/h:ℕ):ℝ))*(if k∣n+1 then 1 else 0) +
    ((((n+1)/k:ℕ):ℝ))*(if h∣n+1 then 1 else 0) -
    (if h∣n+1 then 1 else 0)*(if k∣n+1 then 1 else 0) := by
  rw [←floor_increment n h,←floor_increment n k]
  unfold jumpD
  ring

theorem two_period_overlap (h k t : ℕ) (hh : 0<h) (hk : 0<k)
    (hc : Nat.Coprime h k) (ht : 0<t) (ht' : t<2*(h*k)) :
    h∣t ∧ k∣t ↔ t=h*k := by
  constructor
  · intro hdiv
    have hL : Nat.lcm h k=h*k := (Nat.lcm_eq_mul_iff).2 (Or.inr (Or.inr hc))
    have hP : h*k∣t := by rw [←hL,Nat.lcm_dvd_iff]; exact hdiv
    obtain ⟨q,hq⟩ := hP
    have hp : 0<h*k := Nat.mul_pos hh hk
    have hq0 : 0<q := by by_contra! e; simp [show q=0 by omega] at hq; omega
    have hq2 : q<2 := by
      by_contra! e
      have H := Nat.mul_le_mul_left (h*k) e
      rw [←hq,Nat.mul_comm (h*k) 2] at H
      omega
    rw [hq,show q=1 by omega,mul_one]
  · rintro rfl
    exact ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩

theorem two_period_div_pred (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    (2*(h*k)-1)/h=2*k-1 := by
  rw [show 2*(h*k)=h*(2*k) by ring]
  exact range_div_prod_pred h (2*k) hh (by positivity)

theorem prefix_jump_group (h k : ℕ) (hh : 0<h) (hk : 0<k)
    (hc : Nat.Coprime h k) :
    (∑ i ∈ (Finset.range (2*(h*k)-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
       ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)+
         ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*prefixR (i+1))) =
    (∑ j ∈ Finset.range (2*k-1), ((h:ℝ)*Real.log ((h*(j+1):ℕ):ℝ) +
         (k:ℝ)*((h*(j+1)/k:ℕ):ℝ)/((j+1:ℕ):ℝ))) +
    (∑ j ∈ Finset.range (2*h-1), ((k:ℝ)*Real.log ((k*(j+1):ℕ):ℝ) +
         (h:ℝ)*((k*(j+1)/h:ℕ):ℝ)/((j+1:ℕ):ℝ))) - 1 := by
  let P := h*k
  let n := 2*P-1
  let A (i : ℕ) := (h:ℝ)*prefixL (i+1) + ((h:ℝ)*k)*((((i+1)/k:ℕ):ℝ))*prefixR (i+1)
  let B (i : ℕ) := (k:ℝ)*prefixL (i+1) + ((h:ℝ)*k)*((((i+1)/h:ℕ):ℝ))*prefixR (i+1)
  let C (i : ℕ) := ((h:ℝ)*k)*prefixR (i+1)
  have hp : 0<P := Nat.mul_pos hh hk
  have hf : (∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1),
       ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)+
         ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*prefixR (i+1))) =
     ∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)+
         ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*prefixR (i+1)) := by
    have e := jump_sum_filter h k n prefixL (fun i=>-((h:ℝ)*k)*prefixR i)
    convert e.symm using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  rw [hf]
  have hd : (∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)+
         ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*prefixR (i+1))) =
      ∑ i ∈ Finset.range n, ((if h∣i+1 then A i else 0)+(if k∣i+1 then B i else 0)-
          (if h∣i+1 ∧ k∣i+1 then C i else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [jumpC_increment,jumpD_increment_after]
    by_cases ha : h∣i+1 <;> by_cases hb : k∣i+1 <;> simp [ha,hb,A,B,C] <;> ring
  rw [hd,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
  have hov : (∑ i ∈ (Finset.range n).filter (fun i=>h∣i+1 ∧ k∣i+1), C i)=1 := by
    have es : (Finset.range n).filter (fun i=>h∣i+1 ∧ k∣i+1) = {P-1} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      constructor
      · intro hi
        have hP := (two_period_overlap h k (i+1) hh hk hc (by omega)
          (by dsimp [n,P] at hi; omega)).1 hi.2
        dsimp [P]
        omega
      · intro hi
        subst i
        have e : P-1+1=P := Nat.sub_add_cancel hp
        rw [e]
        exact ⟨by dsimp [n]; omega,dvd_mul_right _ _,dvd_mul_left _ _⟩
    rw [es,Finset.sum_singleton]
    unfold C prefixR
    rw [Nat.sub_add_cancel hp]
    dsimp [P]
    push_cast
    field_simp
  rw [hov,sum_divisible_grid h n hh,sum_divisible_grid k n hk]
  have eh : n/h=2*k-1 := two_period_div_pred h k hh hk
  have ek : n/k=2*h-1 := by dsimp [n,P]; rw [Nat.mul_comm h k]; exact two_period_div_pred k h hk hh
  rw [eh,ek]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    unfold A prefixL prefixR
    rw [Nat.sub_add_cancel (Nat.mul_pos hh (by omega))]
    push_cast
    field_simp
    <;> ring
  · apply Finset.sum_congr rfl
    intro j hj
    unfold B prefixL prefixR
    rw [Nat.sub_add_cancel (Nat.mul_pos hk (by omega))]
    push_cast
    field_simp
    <;> ring

#print axioms prefix_jump_group
end ATK.D256Tail
