import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import ATK.HodgeAnalitico

/-!
# Hodge, objeto 1b: as cartas afins de `ℙᴺ(ℂ)`

`ℙᴺ(ℂ)` (com a topologia quociente de `ATK.HodgeAnalitico`) recebe o atlas das cartas afins:

* `Uaf i = {[v] : vᵢ ≠ 0}` é aberto (`isOpen_Uaf`);
* `coord i [v] = (v_{succAbove i j} / vᵢ)_j`, bem definida (`coordV_smul`);
* `secao i z = [z com 1 inserido na posição i]`, inversa de `coord i` em `Uaf i`;
* `carta i : OpenPartialHomeomorph (PN N) (Fin N → ℂ)` com fonte `Uaf i` e alvo `ℂᴺ`;
* `ChartedSpace (Fin N → ℂ) (PN N)`: `ℙᴺ(ℂ)` é uma variedade topológica de dimensão complexa `N`.

As transições são racionais (`coord j ∘ secao i`), o passo seguinte para a estrutura holomorfa.
-/

open Topology ATK.HodgeAnalitico

namespace ATK.HodgeCartas

variable {N : ℕ}

/-! ## Os abertos afins -/

/-- `Uᵢ = {[v] : vᵢ ≠ 0}`. -/
def Uaf (i : Fin (N + 1)) : Set (PN N) := {p | p.rep i ≠ 0}

theorem mem_Uaf_mk (i : Fin (N + 1)) (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Uaf i ↔ v i ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  simp only [Uaf, Set.mem_ofPred_eq, ← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero a.ne_zero h⟩

theorem isOpen_Uaf (i : Fin (N + 1)) : IsOpen (Uaf i : Set (PN N)) := by
  rw [← (isQuotientMap_mk' N).isOpen_preimage]
  have : (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) ⁻¹' Uaf i =
      {v : {v : V N // v ≠ 0} | v.1 i ≠ 0} := by
    ext ⟨v, hv⟩
    exact mem_Uaf_mk i v hv
  rw [this]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-! ## Coordenadas afins -/

/-- `coordV i v = (v_{succAbove i j} / vᵢ)_j`. -/
noncomputable def coordV (i : Fin (N + 1)) (v : V N) : Fin N → ℂ :=
  fun j => v (i.succAbove j) / v i

theorem coordV_smul (i : Fin (N + 1)) (v : V N) {t : ℂ} (ht : t ≠ 0) :
    coordV i (t • v) = coordV i v := by
  funext j
  simp only [coordV, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ht

/-- A carta afim `i` como função em `ℙᴺ(ℂ)`. -/
noncomputable def coord (i : Fin (N + 1)) : PN N → (Fin N → ℂ) :=
  Projectivization.lift (fun v => coordV i v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
    have ht : t ≠ 0 := by rintro rfl; simp at ha
    exact coordV_smul i b ht)

@[simp] theorem coord_mk (i : Fin (N + 1)) (v : V N) (hv : v ≠ 0) :
    coord i (Projectivization.mk ℂ v hv) = coordV i v := rfl

/-- O vetor `z` com `1` inserido na posição `i`. -/
def levanta (i : Fin (N + 1)) (z : Fin N → ℂ) : V N := Fin.insertNth i 1 z

theorem levanta_ne_zero (i : Fin (N + 1)) (z : Fin N → ℂ) : levanta i z ≠ 0 := by
  intro h
  have := congrFun h i
  simp [levanta] at this

/-- A inversa da carta: `z ↦ [levanta i z]`. -/
noncomputable def secao (i : Fin (N + 1)) (z : Fin N → ℂ) : PN N :=
  Projectivization.mk ℂ (levanta i z) (levanta_ne_zero i z)

theorem secao_mem (i : Fin (N + 1)) (z : Fin N → ℂ) : secao i z ∈ Uaf i := by
  rw [secao, mem_Uaf_mk]
  simp [levanta]

theorem coord_secao (i : Fin (N + 1)) (z : Fin N → ℂ) : coord i (secao i z) = z := by
  funext j
  simp [secao, coordV, levanta]

theorem secao_coord (i : Fin (N + 1)) {p : PN N} (hp : p ∈ Uaf i) : secao i (coord i p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
  have hvi : v i ≠ 0 := (mem_Uaf_mk i v hv).mp hp
  rw [coord_mk, secao, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (v i)⁻¹ (inv_ne_zero hvi), ?_⟩
  funext k
  show (v i)⁻¹ * v k = levanta i (coordV i v) k
  induction k using Fin.succAboveCases i with
  | x => simp [levanta, hvi]
  | p j =>
    simp only [levanta, coordV, Fin.insertNth_apply_succAbove]
    field_simp

/-! ## Continuidade -/

theorem continuous_levanta (i : Fin (N + 1)) : Continuous (levanta (N := N) i) := by
  refine continuous_pi fun k => ?_
  induction k using Fin.succAboveCases i with
  | x => simp only [levanta, Fin.insertNth_apply_same]; exact continuous_const
  | p j => simp only [levanta, Fin.insertNth_apply_succAbove]; exact continuous_apply j

theorem continuous_secao (i : Fin (N + 1)) : Continuous (secao (N := N) i) :=
  (continuous_mk' N).comp ((continuous_levanta i).subtype_mk _)

theorem continuousOn_coord (i : Fin (N + 1)) : ContinuousOn (coord (N := N) i) (Uaf i) := by
  rw [(isQuotientMap_mk' N).continuousOn_isOpen_iff (isOpen_Uaf i)]
  intro v hv
  have hvi : v.1 i ≠ 0 := (mem_Uaf_mk i v.1 v.2).mp hv
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun v : {v : V N // v ≠ 0} => coordV i v.1) v
  refine continuousAt_pi.mpr fun j => ?_
  exact ((continuous_apply _).comp continuous_subtype_val).continuousAt.div
    ((continuous_apply i).comp continuous_subtype_val).continuousAt hvi

/-! ## As cartas e o atlas -/

/-- A carta afim `i`. -/
noncomputable def carta (i : Fin (N + 1)) : OpenPartialHomeomorph (PN N) (Fin N → ℂ) where
  toFun := coord i
  invFun := secao i
  source := Uaf i
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun z _ => secao_mem i z
  left_inv' := fun _ hp => secao_coord i hp
  right_inv' := fun z _ => coord_secao i z
  open_source := isOpen_Uaf i
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_coord i
  continuousOn_invFun := (continuous_secao i).continuousOn

/-- Todo ponto está em algum aberto afim. -/
theorem existe_indice (p : PN N) : ∃ i, p ∈ Uaf i := by
  by_contra h
  push Not at h
  exact p.rep_nonzero (funext fun i => by simpa [Uaf] using h i)

/-- Índice escolhido para cada ponto. -/
noncomputable def indice (p : PN N) : Fin (N + 1) := (existe_indice p).choose

/-- `ℙᴺ(ℂ)` é uma variedade topológica modelada em `ℂᴺ`. -/
noncomputable instance chartedSpace : ChartedSpace (Fin N → ℂ) (PN N) where
  atlas := Set.range carta
  chartAt p := carta (indice p)
  mem_chart_source p := (existe_indice p).choose_spec
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- Transição entre as cartas `i` e `j`: racional nas coordenadas. -/
theorem transicao (i j : Fin (N + 1)) (z : Fin N → ℂ) :
    coord j (secao i z) = coordV j (levanta i z) := rfl


/-! ## Estrutura holomorfa -/

theorem contDiff_levanta_apply (i : Fin (N + 1)) (m : Fin (N + 1)) :
    ContDiff ℂ ω (fun z : Fin N → ℂ => levanta i z m) := by
  induction m using Fin.succAboveCases i with
  | x => simp only [levanta, Fin.insertNth_apply_same]; exact contDiff_const
  | p k => simp only [levanta, Fin.insertNth_apply_succAbove]; exact contDiff_pi.mp contDiff_id k

theorem contDiffOn_transicao (i j : Fin (N + 1)) :
    ContDiffOn ℂ ω (fun z => coord j (secao i z)) {z | secao i z ∈ Uaf j} := by
  have hdom : {z | secao i z ∈ Uaf j} = {z : Fin N → ℂ | levanta i z j ≠ 0} := by
    ext z; exact mem_Uaf_mk j _ _
  rw [hdom]
  refine contDiffOn_pi.mpr fun k => ?_
  exact ((contDiff_levanta_apply i _).contDiffOn).div (contDiff_levanta_apply i j).contDiffOn
    fun z hz => hz

/-- **`ℙᴺ(ℂ)` é uma variedade complexa** (holomorfa, `ω`) de dimensão `N`: as transições entre
cartas afins são holomorfas. -/
theorem isManifold_PN : IsManifold (modelWithCornersSelf ℂ (Fin N → ℂ)) ω (PN N) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id_eq, id_eq, Set.inter_univ, Function.comp_id, Function.id_comp]
  refine (contDiffOn_transicao i j).mono ?_
  intro z hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff, Set.mem_preimage] at hz
  exact hz.2

end ATK.HodgeCartas

#print axioms ATK.HodgeCartas.isOpen_Uaf
#print axioms ATK.HodgeCartas.coord_secao
#print axioms ATK.HodgeCartas.secao_coord
#print axioms ATK.HodgeCartas.continuousOn_coord
#print axioms ATK.HodgeCartas.carta
#print axioms ATK.HodgeCartas.chartedSpace
#print axioms ATK.HodgeCartas.contDiffOn_transicao
#print axioms ATK.HodgeCartas.isManifold_PN
