import ATK.LEGIShaPersistentCardinality20261230
import Mathlib.Topology.Instances.AddCircle.Defs

open Classical
namespace ATK.BSDShaPairingRadical
open ATK.BSDShaPersistentPrimary ATK.BSDShaLayerDimensions
open ATK.FiniteTorsionLayers ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional
open ATK.BSDShaTorsion ATK.LEGIShaPersistentCardinality

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- Any bilinear pairing annihilates a divisible coordinate when the other
coordinate has finite order. The codomain need not be a field. -/
theorem persistent_left_radical (p : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (b : G →+ (G →+ A))
    (x : persistentPrimary G p) (y : G)
    (ht : ∃ n : ℕ, 0 < n ∧ n • y = 0) : b x.val y = 0 := by
  obtain ⟨n, hn, hy⟩ := ht
  obtain ⟨z,hz⟩ := persistentPrimary_nat_surjective G p hp hf n hn.ne' x
  have hz' : n • z.val = x.val := congrArg Subtype.val hz
  calc
    b x.val y = b (n • z.val) y := by rw [hz']
    _ = n • b z.val y := by rw [map_nsmul]; rfl
    _ = b z.val (n • y) := (map_nsmul (b z.val) n y).symm
    _ = 0 := by rw [hy,map_zero]

theorem persistent_right_radical (p : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (b : G →+ (G →+ A))
    (x : G) (y : persistentPrimary G p)
    (ht : ∃ n : ℕ, 0 < n ∧ n • x = 0) : b x y.val = 0 := by
  obtain ⟨n, hn, hx⟩ := ht
  obtain ⟨z,hz⟩ := persistentPrimary_nat_surjective G p hp hf n hn.ne' y
  have hz' : n • z.val = y.val := congrArg Subtype.val hz
  calc
    b x y.val = b x (n • z.val) := by rw [hz']
    _ = n • b x z.val := map_nsmul (b x) n z.val
    _ = b (n • x) z.val := by rw [map_nsmul]; rfl
    _ = 0 := by rw [hx,map_zero]; rfl

/-- The actual elliptic Sha, not a model replacing its arithmetic, lies
under this obstruction for every bilinear pairing into every abelian
group. The theorem does not assert that the Cassels–Tate pairing has
already been constructed. -/
theorem sha_persistent_radical (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) (b : sha E →+ (sha E →+ A))
    (x : persistentPrimary (sha E) p) (y : sha E) :
    b x.val y = 0 ∧ b y x.val = 0 :=
  ⟨persistent_left_radical p hp (finite_sha_layer E p hp.pos) b x y (sha_torsion E y),
   persistent_right_radical p hp (finite_sha_layer E p hp.pos) b y x (sha_torsion E y)⟩

/-- All such pairings on the full Sha are unchanged after deleting the
specified persistent coordinates through the genuine retraction.
This is an equality of values for arbitrary x,y, not a cardinal estimate. -/
theorem sha_pairing_reduced_coordinates (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) (b : sha E →+ (sha E →+ A))
    (r : sha E →+ persistentPrimary (sha E) p) (x y : sha E) :
    b x y = b (x-(r x).val) (y-(r y).val) := by
  have hx := (sha_persistent_radical E p hp b (r x) y).1
  have hy := (sha_persistent_radical E p hp b (r y) (x-(r x).val)).2
  calc
    b x y = b (x-(r x).val) y := by rw [map_sub, AddMonoidHom.sub_apply, hx, sub_zero]
    _ = b (x-(r x).val) (y-(r y).val) := by
      rw [(b (x-(r x).val)).map_sub, hy, sub_zero]

/-- A pairing with trivial left radical on the *full* Sha would exclude
the persistent factor. Perfectness on the reduced quotient is not such
a hypothesis. -/
theorem sha_no_persistent_of_full_nondegenerate
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (b : sha E →+ (sha E →+ A))
    (h : ∀ x : sha E, (∀ y : sha E, b x y = 0) → x = 0) :
    Subsingleton (persistentPrimary (sha E) p) := by
  constructor
  intro x y
  apply Subtype.ext
  exact (h x.val (fun z => (sha_persistent_radical E p hp b x z).1)).trans
    (h y.val (fun z => (sha_persistent_radical E p hp b y z).1)).symm

/-- Actual primary Sha is finite if a full nondegenerate pairing is
independently proved. This supplies no claim of that nondegeneracy. -/
theorem sha_primary_finite_of_full_nondegenerate
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (b : sha E →+ (sha E →+ A))
    (h : ∀ x : sha E, (∀ y : sha E, b x y = 0) → x = 0) :
    Finite (primaryComponent (sha E) p) := by
  letI := sha_no_persistent_of_full_nondegenerate E p hp b h
  obtain ⟨r,hr,hfin,⟨e⟩⟩ := sha_primary_split E p hp
  letI := hfin
  exact Finite.of_injective e e.injective

#print axioms persistent_left_radical
#print axioms persistent_right_radical
#print axioms sha_persistent_radical
#print axioms sha_pairing_reduced_coordinates
#print axioms sha_no_persistent_of_full_nondegenerate
#print axioms sha_primary_finite_of_full_nondegenerate
end ATK.BSDShaPairingRadical
