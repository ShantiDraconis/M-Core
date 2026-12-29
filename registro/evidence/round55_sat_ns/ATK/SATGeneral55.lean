import ATK.FracoesSATMedia
open Finset
namespace ATK.Fracoes.SATGeneral55
variable {n k : ℕ}

/-- O padrão de `v` nas três variáveis `x`. -/
def padrao (x : Fin k → Fin n) (v : Fin n → Bool) : Fin k → Bool := fun l => v (x l)

/-- Inversão dos bits marcados por `d`. -/
def inverte (d v : Fin n → Bool) : Fin n → Bool := fun m => xor (v m) (d m)

theorem inverte_inverte (d v : Fin n → Bool) : inverte d (inverte d v) = v := by
  funext m
  simp only [inverte]
  cases v m <;> cases d m <;> rfl

/-- Os bits onde os padrões `t` e `t'` diferem. -/
def dif (x : Fin k → Fin n) (t t' : Fin k → Bool) : Fin n → Bool :=
  fun m => decide (∃ l, x l = m ∧ t l ≠ t' l)

theorem dif_symm (x : Fin k → Fin n) (t t' : Fin k → Bool) : dif x t t' = dif x t' t := by
  funext m
  simp only [dif, ne_comm]

theorem padrao_inverte {x : Fin k → Fin n} (hx : Function.Injective x) {t t' : Fin k → Bool}
    {v : Fin n → Bool} (h : padrao x v = t) : padrao x (inverte (dif x t t') v) = t' := by
  funext l
  have hv : v (x l) = t l := congrFun h l
  have hd : dif x t t' (x l) = decide (t l ≠ t' l) := by
    unfold dif
    refine decide_eq_decide.mpr ⟨fun ⟨l', hl', hne⟩ => ?_, fun hne => ⟨l, rfl, hne⟩⟩
    rw [hx hl'] at hne
    exact hne
  simp only [padrao, inverte, hv, hd]
  cases t l <;> cases t' l <;> rfl

theorem card_padrao {x : Fin k → Fin n} (hx : Function.Injective x) (t t' : Fin k → Bool) :
    (univ.filter (fun v => padrao x v = t)).card = (univ.filter (fun v => padrao x v = t')).card := by
  refine Finset.card_nbij' (inverte (dif x t t')) (inverte (dif x t t')) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    exact padrao_inverte hx hv
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    rw [dif_symm]
    exact padrao_inverte hx hv
  · intro v _
    exact inverte_inverte _ _
  · intro v _
    exact inverte_inverte _ _

/-- **Cada um dos 8 padrões tem `2ⁿ/8` atribuições.** -/
theorem card_padrao_pow {x : Fin k → Fin n} (hx : Function.Injective x) (t : Fin k → Bool) :
    2^k * (univ.filter (fun v => padrao x v = t)).card = 2 ^ n := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := padrao x) (s := (univ : Finset (Fin n → Bool)))
    (t := (univ : Finset (Fin k → Bool))) (fun _ _ => mem_univ _)
  rw [Finset.sum_congr rfl (fun t' _ => card_padrao hx t' t), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  exact hsum.symm

theorem card_satisfaz_pow {x : Fin k → Fin n} (hx : Function.Injective x) (s : Fin k → Bool) :
    2^k * (univ.filter (fun v : Fin n → Bool => ∃ l, v (x l) = s l)).card + 2^n = 2^k * 2^n := by
  have hc : univ.filter (fun v : Fin n → Bool => ¬ ∃ l, v (x l) = s l) =
      univ.filter (fun v => padrao x v = fun l => !(s l)) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, not_exists, padrao, funext_iff]
    refine forall_congr' fun l => ?_
    cases v (x l) <;> cases s l <;> simp
  have h1 := card_padrao_pow hx (fun l => !(s l))
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n → Bool))) (fun v => ∃ l, v (x l) = s l)
  rw [hc, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  have h3 := congrArg (fun a : ℕ => 2^k * a) h2
  rw [Nat.mul_add,h1] at h3
  exact h3


variable {m : ℕ} (vars : Fin m → Fin k → Fin n) (sgn : Fin m → Fin k → Bool)
def numSat (v : Fin n → Bool) : ℕ := (univ.filter (fun c => ∃ l, v (vars c l) = sgn c l)).card

theorem media_general (hinj : ∀ c, Function.Injective (vars c)) :
    2^k * (∑ v : Fin n → Bool, numSat vars sgn v) + m*2^n = 2^k*m*2^n := by
  have e : (∑ v : Fin n → Bool, numSat vars sgn v) =
      ∑ c : Fin m, (univ.filter (fun v : Fin n → Bool => ∃ l, v (vars c l) = sgn c l)).card := by
    simp only [numSat, Finset.card_filter]
    exact Finset.sum_comm
  rw [e, Finset.mul_sum]
  have h := Finset.sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun c _ => card_satisfaz_pow (hinj c) (sgn c))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  calc
    _ = m * (2^k * 2^n) := h
    _ = _ := by ring

theorem existe_general (hinj : ∀ c, Function.Injective (vars c)) :
    ∃ v : Fin n → Bool, 2^k * m ≤ 2^k * numSat vars sgn v + m := by
  by_contra h
  push_neg at h
  have hh : (∑ v : Fin n → Bool, (2^k * numSat vars sgn v + m)) <
      ∑ _v : Fin n → Bool, 2^k*m :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun v _ => h v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
    show 2^n*m=m*2^n by ring,media_general vars sgn hinj] at hh
  have he : (2:ℕ)^n * (2^k*m)=2^k*m*2^n := by ring
  rw [he] at hh
  exact lt_irrefl _ hh

#print axioms card_padrao_pow
#print axioms card_satisfaz_pow
#print axioms media_general
#print axioms existe_general
end ATK.Fracoes.SATGeneral55
