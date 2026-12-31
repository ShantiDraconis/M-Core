import Mathlib
import ATK.Conditional.Hodge

/-!
# B5: Lefschetz transport with explicit cycle-class square

This file isolates the actual middle-to-divisor transport used for the
codimension d−1 known case. It does not assert existence of a faithful geometric
Hodge model or the hard Lefschetz theorem. A complex linear equivalence alone
is not enough: reflection of the (p,p) sector and compatibility of rational
cycle classes must both be supplied by geometry.
-/

namespace ATK.HodgeLefschetzTransport

section Complement

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An invertible map respecting the two complementary summands reflects
membership of the distinguished summand. The inverse is not assumed to
respect it. -/
theorem reflects_summand
    (L : V ≃ₗ[K] W) (H R : Submodule K V) (H' R' : Submodule K W)
    (hs : H ⊔ R = ⊤) (hd : Disjoint H' R')
    (hH : ∀ x ∈ H, L x ∈ H') (hR : ∀ x ∈ R, L x ∈ R')
    (v : V) (hv : L v ∈ H') : v ∈ H := by
  have hm : v ∈ H ⊔ R := by rw [hs]; trivial
  rw [Submodule.mem_sup] at hm
  obtain ⟨a, ha, b, hb, hab⟩ := hm
  have he : L b = L v - L a := by
    rw [← hab, map_add, add_sub_cancel_left]
  have hba : L b ∈ H' := by rw [he]; exact H'.sub_mem hv (hH a ha)
  have hb0 : L b = 0 := (Submodule.disjoint_def.mp hd) _ hba (hR b hb)
  have hb0' : b = 0 := L.injective (by simpa using hb0)
  simpa [← hab, hb0'] using ha

theorem maps_summand_onto
    (L : V ≃ₗ[K] W) (H R : Submodule K V) (H' R' : Submodule K W)
    (hs : H ⊔ R = ⊤) (hd : Disjoint H' R')
    (hH : ∀ x ∈ H, L x ∈ H') (hR : ∀ x ∈ R, L x ∈ R') :
    Submodule.map L.toLinearMap H = H' := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hH x hx
  · intro y hy
    have h : L (L.symm y) ∈ H' := by simpa using hy
    exact ⟨L.symm y, reflects_summand L H R H' R' hs hd hH hR _ h,
      L.apply_symm_apply y⟩

end Complement

section CycleClasses

variable {D T ZD ZT : Type*}
  [AddCommGroup D] [Module ℚ D] [AddCommGroup T] [Module ℚ T]
  [AddCommGroup ZD] [Module ℚ ZD] [AddCommGroup ZT] [Module ℚ ZT]

/-- Cup product by a power of an ample divisor transports cycles through a
commutative cycle-class square, not through a cohomology isomorphism alone. -/
theorem transport_cycle
    (L : D ≃ₗ[ℚ] T) (I : ZD →ₗ[ℚ] ZT)
    (clD : ZD →ₗ[ℚ] D) (clT : ZT →ₗ[ℚ] T)
    (hcl : ∀ z, clT (I z) = L (clD z))
    {a : T} {z : ZD} (hz : clD z = L.symm a) :
    clT (I z) = a := by
  rw [hcl, hz, L.apply_symm_apply]

theorem image_range_transport
    (L : D ≃ₗ[ℚ] T) (I : ZD →ₗ[ℚ] ZT)
    (clD : ZD →ₗ[ℚ] D) (clT : ZT →ₗ[ℚ] T)
    (hcl : ∀ z, clT (I z) = L (clD z)) :
    Submodule.map L.toLinearMap (LinearMap.range clD) ≤ (LinearMap.range clT) := by
  rintro a ⟨x, ⟨z, rfl⟩, rfl⟩
  exact ⟨I z, hcl z⟩

/-- A cycle-class map that realizes a spanning family realizes the full vector
space; this is the linear part of the component and point cases. -/
theorem cycle_classes_span
    (cl : ZD →ₗ[ℚ] D) (S : Set D)
    (hS : Submodule.span ℚ S = ⊤)
    (hcl : ∀ a ∈ S, ∃ z, cl z = a) :
    Function.Surjective cl := by
  have hle : Submodule.span ℚ S ≤ (LinearMap.range cl) :=
    Submodule.span_le.mpr fun a ha => hcl a ha
  rw [hS] at hle
  intro a
  exact hle (show a ∈ (⊤ : Submodule ℚ D) by trivial)

end CycleClasses

section RationalDescent
variable {D T DC TC ZD ZT : Type*}
  [AddCommGroup D] [Module ℚ D] [AddCommGroup T] [Module ℚ T]
  [AddCommGroup DC] [Module ℂ DC] [AddCommGroup TC] [Module ℂ TC]
  [AddCommGroup ZD] [Module ℚ ZD] [AddCommGroup ZT] [Module ℚ ZT]

/-- Rational Hodge preimage by hard Lefschetz. The complex splitting and
commuting rationalization square prove that the rational inverse lies in
the (1,1) sector, rather than postulating that conclusion. -/
theorem rational_hodge_preimage
    (Lq : D ≃ₗ[ℚ] T) (Lc : DC ≃ₗ[ℂ] TC)
    (incD : D → DC) (incT : T → TC)
    (HD RD : Submodule ℂ DC) (HT RT : Submodule ℂ TC)
    (hs : HD ⊔ RD = ⊤) (hd : Disjoint HT RT)
    (hH : ∀ x ∈ HD, Lc x ∈ HT) (hR : ∀ x ∈ RD, Lc x ∈ RT)
    (hcomm : ∀ x, Lc (incD x) = incT (Lq x))
    {a : T} (ha : incT a ∈ HT) :
    incD (Lq.symm a) ∈ HD := by
  apply reflects_summand Lc HD RD HT RT hs hd hH hR
  rw [hcomm, Lq.apply_symm_apply]
  exact ha

/-- Genuine conditional geometric step: Lefschetz (1,1) plus a rational
hard-Lefschetz map respecting Hodge decomposition and the cycle product
give the codimension d−1 algebraicity witness. No high-codimension
algebraicity hypothesis is used. -/
theorem near_top_cycle
    (Lq : D ≃ₗ[ℚ] T) (Lc : DC ≃ₗ[ℂ] TC)
    (incD : D → DC) (incT : T → TC)
    (HD RD : Submodule ℂ DC) (HT RT : Submodule ℂ TC)
    (hs : HD ⊔ RD = ⊤) (hd : Disjoint HT RT)
    (hH : ∀ x ∈ HD, Lc x ∈ HT) (hR : ∀ x ∈ RD, Lc x ∈ RT)
    (hcomm : ∀ x, Lc (incD x) = incT (Lq x))
    (I : ZD →ₗ[ℚ] ZT)
    (clD : ZD →ₗ[ℚ] D) (clT : ZT →ₗ[ℚ] T)
    (hcl : ∀ z, clT (I z) = Lq (clD z))
    (hDiv : ∀ x : D, incD x ∈ HD → ∃ z, clD z = x)
    {a : T} (ha : incT a ∈ HT) :
    ∃ Z : ZT, clT Z = a := by
  obtain ⟨z, hz⟩ := hDiv (Lq.symm a)
    (rational_hodge_preimage Lq Lc incD incT HD RD HT RT hs hd hH hR hcomm ha)
  exact ⟨I z, transport_cycle Lq I clD clT hcl hz⟩

end RationalDescent

end ATK.HodgeLefschetzTransport

#print axioms ATK.HodgeLefschetzTransport.reflects_summand
#print axioms ATK.HodgeLefschetzTransport.maps_summand_onto
#print axioms ATK.HodgeLefschetzTransport.transport_cycle
#print axioms ATK.HodgeLefschetzTransport.image_range_transport
#print axioms ATK.HodgeLefschetzTransport.cycle_classes_span
#print axioms ATK.HodgeLefschetzTransport.rational_hodge_preimage
#print axioms ATK.HodgeLefschetzTransport.near_top_cycle
