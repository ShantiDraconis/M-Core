import ATK.WilsonSiteCut
import Mathlib.MeasureTheory.Integral.Prod

namespace ATK.WilsonSiteProduct
open ATK.WilsonSiteCut ATK.WilsonSiteReflection ATK.BaseRedeCalibre ATK.BaseWilsonMedida
open MeasureTheory
variable {d m : ℕ} [NeZero (2*m)]

abbrev Edge (d m : ℕ) := Sitio d (2*m) × Fin d

def boundary (τ : Fin d) (p : Edge d m) : Prop :=
  p.2 ≠ τ ∧ (time τ p.1 = 0 ∨ time τ p.1 = m)

def positive (τ : Fin d) (p : Edge d m) : Prop :=
  closedHalfLink τ p.1 p.2 ∧ ¬ boundary τ p

def reflectEdge (τ : Fin d) (p : Edge d m) : Edge d m :=
  (if p.2 = τ then site τ p.1 - e τ else site τ p.1, p.2)

theorem reflectEdge_involution (τ : Fin d) (p : Edge d m) :
    reflectEdge τ (reflectEdge τ p) = p := by
  rcases p with ⟨x,i⟩
  by_cases h : i = τ
  · simp [reflectEdge, h, site_sub_time, site_involution]
  · simp [reflectEdge, h, site_involution]

theorem boundary_half (τ : Fin d) (p : Edge d m) (h : boundary τ p) :
    closedHalfLink τ p.1 p.2 := by
  rcases h with ⟨hi, h₀ | hm⟩
  · simp [closedHalfLink, hi, h₀]
  · simp [closedHalfLink, hi, hm]

theorem boundary_fixed (τ : Fin d) (p : Edge d m) (h : boundary τ p) :
    reflectEdge τ p = p := by
  rcases p with ⟨x,i⟩
  rcases h with ⟨hi, h₀ | hm⟩
  · have hx : x τ = 0 := (ZMod.val_eq_zero _).mp h₀
    simp only [reflectEdge, hi, ite_false, Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = τ
    · subst j
      simp [site, hx]
    · simp [site, hj]
  · have hval : (-x τ).val = (x τ).val := by
      have hmpos : 0 < m := by have := NeZero.pos (2*m); omega
      have hne : x τ ≠ 0 := by
        intro hz
        simp [time, hz] at hm
        omega
      simp [ZMod.neg_val, hne, show (x τ).val = m from hm]; omega
    have hx : -x τ = x τ := ZMod.val_injective _ hval
    simp only [reflectEdge, hi, ite_false, Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = τ
    · subst j
      simp [site, hx]
    · simp [site, hj]

theorem boundary_reflect_iff (τ : Fin d) (p : Edge d m) :
    boundary τ (reflectEdge τ p) ↔ boundary τ p := by
  constructor
  · intro h
    have he := boundary_fixed τ (reflectEdge τ p) h
    rw [reflectEdge_involution] at he
    rwa [← he] at h
  · intro h
    rwa [boundary_fixed τ p h]

theorem reflected_half_iff (τ : Fin d) (p : Edge d m) :
    closedHalfLink τ (reflectEdge τ p).1 (reflectEdge τ p).2 ↔
      ¬ positive τ p := by
  rcases p with ⟨x,i⟩
  have hx := time_lt τ x
  have hm : 0 < m := by omega
  by_cases hi : i = τ
  · simp only [reflectEdge, hi, ite_true, closedHalfLink,
      temporal_reflection_time, positive, boundary, not_true_eq_false, false_and, not_false_eq_true, and_true]
    omega
  · simp only [reflectEdge, hi, ite_false, closedHalfLink, space_reflection_time,
      positive, boundary, not_false_eq_true, true_and]
    split_ifs <;> omega

theorem reflected_positive_iff (τ : Fin d) (p : Edge d m) :
    positive τ (reflectEdge τ p) ↔ ¬ boundary τ p ∧ ¬ positive τ p := by
  unfold positive at *
  rw [reflected_half_iff, boundary_reflect_iff]
  -- keep the original closed-half predicate on the right
  unfold positive
  tauto

abbrev B (τ : Fin d) := {p : Edge d m // boundary τ p}
abbrev P (τ : Fin d) := {p : Edge d m // positive τ p}

noncomputable def index (τ : Fin d) : B (m := m) τ ⊕ (P (m := m) τ ⊕ P (m := m) τ) ≃ Edge d m := by
  classical
  exact {
    toFun := fun s => match s with
      | .inl b => b.1
      | .inr (.inl p) => p.1
      | .inr (.inr p) => reflectEdge τ p.1
    invFun := fun p =>
      if hb : boundary τ p then .inl ⟨p,hb⟩
      else if hp : positive τ p then .inr (.inl ⟨p,hp⟩)
      else .inr (.inr ⟨reflectEdge τ p,(reflected_positive_iff τ p).2 ⟨hb,hp⟩⟩)
    left_inv := by
      intro s
      rcases s with b | (p | p)
      · simp [b.property]
      · simp [p.property, p.property.2]
      · have hb : ¬ boundary τ (reflectEdge τ p.1) :=
          fun h => p.property.2 ((boundary_reflect_iff τ p.1).1 h)
        have hp : ¬ positive τ (reflectEdge τ p.1) :=
          fun h => ((reflected_positive_iff τ p.1).1 h).2 p.property
        simp [hb, hp, reflectEdge_involution]
    right_inv := by
      intro p
      by_cases hb : boundary τ p
      · simp [hb]
      · by_cases hp : positive τ p
        · simp [hb,hp]
        · simp [hb,hp,reflectEdge_involution]
  }

variable {G : Type*} [Group G]

def orient (τ : Fin d) (p : P (m := m) τ) (g : G) : G :=
  if p.1.2 = τ then g⁻¹ else g

theorem orient_involution (τ : Fin d) (p : P (m := m) τ) (g : G) :
    orient τ p (orient τ p g) = g := by
  by_cases h : p.1.2 = τ <;> simp [orient,h]

abbrev Configuration (τ : Fin d) (G : Type*) :=
  (B (m := m) τ → G) × ((P (m := m) τ → G) × (P (m := m) τ → G))

noncomputable def assemble (τ : Fin d) (z : Configuration (m := m) τ G) :
    ElosP d (2*m) G := fun p =>
  match (index τ).symm p with
  | .inl b => z.1 b
  | .inr (.inl q) => z.2.1 q
  | .inr (.inr q) => orient τ q (z.2.2 q)

theorem assemble_boundary (τ : Fin d) (z : Configuration (m := m) τ G)
    (b : B (m := m) τ) : assemble τ z b.1 = z.1 b := by
  unfold assemble
  change (match (index τ).symm ((index τ) (.inl b)) with
    | .inl b => z.1 b
    | .inr (.inl q) => z.2.1 q
    | .inr (.inr q) => orient τ q (z.2.2 q)) = _
  rw [Equiv.symm_apply_apply]

theorem assemble_positive (τ : Fin d) (z : Configuration (m := m) τ G)
    (p : P (m := m) τ) : assemble τ z p.1 = z.2.1 p := by
  unfold assemble
  change (match (index τ).symm ((index τ) (.inr (.inl p))) with
    | .inl b => z.1 b
    | .inr (.inl q) => z.2.1 q
    | .inr (.inr q) => orient τ q (z.2.2 q)) = _
  rw [Equiv.symm_apply_apply]

theorem assemble_negative (τ : Fin d) (z : Configuration (m := m) τ G)
    (p : P (m := m) τ) : assemble τ z (reflectEdge τ p.1) = orient τ p (z.2.2 p) := by
  unfold assemble
  change (match (index τ).symm ((index τ) (.inr (.inr p))) with
    | .inl b => z.1 b
    | .inr (.inl q) => z.2.1 q
    | .inr (.inr q) => orient τ q (z.2.2 q)) = _
  rw [Equiv.symm_apply_apply]

def swap (τ : Fin d) (z : Configuration (m := m) τ G) : Configuration (m := m) τ G :=
  (z.1,z.2.2,z.2.1)

theorem reflected_assemble (τ : Fin d) (z : Configuration (m := m) τ G) :
    links τ (curry (assemble τ z)) = curry (assemble τ (swap τ z)) := by
  funext x i
  let p : Edge d m := (x,i)
  by_cases hb : boundary τ p
  · let b : B (m := m) τ := ⟨p,hb⟩
    have hi := hb.1
    have he := boundary_fixed τ p hb
    have hs : site τ x = x := by
      have hh := congrArg Prod.fst he
      simpa [p, reflectEdge, hi] using hh
    simp only [links, show i ≠ τ from hi, ite_false, curry, hs]
    exact (assemble_boundary τ z b).trans (assemble_boundary τ (swap τ z) b).symm
  · by_cases hp : positive τ p
    · let q : P (m := m) τ := ⟨p,hp⟩
      have hn := assemble_negative τ z q
      have hh := assemble_positive τ (swap τ z) q
      by_cases hi : i = τ
      · rw [links, if_pos hi]
        simp only [curry]
        have hn' : assemble τ z (site τ x - e τ, i) = (z.2.2 q)⁻¹ := by
          simpa [p, q, reflectEdge, orient, hi] using hn
        rw [hn', inv_inv]
        exact hh.symm
      · simp only [links, hi, ite_false, curry]
        have hn' : assemble τ z (site τ x,i) = z.2.2 q := by
          simpa [p,q,reflectEdge,orient,hi] using hn
        rw [hn']
        exact hh.symm
    · let q : P (m := m) τ := ⟨reflectEdge τ p,
        (reflected_positive_iff τ p).2 ⟨hb,hp⟩⟩
      have hn := assemble_negative τ (swap τ z) q
      have hpos := assemble_positive τ z q
      have he : reflectEdge τ q.1 = p := reflectEdge_involution τ p
      by_cases hi : i = τ
      · have hpos' : assemble τ z (site τ x - e τ,i) = z.2.1 q := by
          simpa [p,q,reflectEdge,hi] using hpos
        have hn' : assemble τ (swap τ z) p = (z.2.1 q)⁻¹ := by
          rw [he] at hn
          simpa [orient,q,reflectEdge,p,hi,swap] using hn
        rw [links, if_pos hi]
        simp only [curry]
        rw [hpos',hn']
      · have hpos' : assemble τ z (site τ x,i) = z.2.1 q := by
          simpa [p,q,reflectEdge,hi] using hpos
        have hn' : assemble τ (swap τ z) p = z.2.1 q := by
          rw [he] at hn
          simpa [orient,q,reflectEdge,p,hi,swap] using hn
        simp only [links,hi,ite_false,curry]
        rw [hpos',hn']

#print axioms reflectEdge_involution
#print axioms boundary_half
#print axioms boundary_fixed
#print axioms boundary_reflect_iff
#print axioms reflected_half_iff
#print axioms reflected_positive_iff
#print axioms index
#print axioms orient_involution
#print axioms assemble_boundary
#print axioms assemble_positive
#print axioms assemble_negative
#print axioms reflected_assemble
end ATK.WilsonSiteProduct
