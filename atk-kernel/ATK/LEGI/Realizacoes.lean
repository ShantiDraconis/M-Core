import Mathlib
import ATK.Conditional.BSD
import ATK.Conditional.Beal
import ATK.YMConstanteOtima
-- Serve a: RH, BSD B6/O6/O7, NS O3, PNP, Hodge B5/O5, YM B7/O8, Beal (realizações e iffs com a coordenada residual); sem baixa.

/-!
# ATK.LEGI — Lógica de Expressão Genética Inversa (estrutura auxiliar)

Formalização das identidades da LEGI e da LIER (fundamentação definida pelo titular em 30/12).

* (a) A transformação de Hadamard de quatro coordenadas `(a,b,c,d) ↦ (u,v,w,z)`, a identidade
  `u²+v²+w²+z² = 4(a²+b²+c²+d²)` e a inversa.
* (b) A involução `𝔍` (`𝔍² = Id`), `𝔎 = 𝔍 ∘ 𝔊 ∘ 𝔍` e `𝔎ⁿ = 𝔍 ∘ 𝔊ⁿ ∘ 𝔍`.
* (c) As realizações por folha (RH, BSD O6, Sha, NS, PNP, Hodge, YM, Beal).
* (d) Para RH, BSD (B6/O6), Hodge e Beal, a equivalência entre a folha e a anulação da
  coordenada residual, sem hipótese nova.

Estado: estrutura auxiliar. Cada coordenada residual se anula exatamente quando a folha vale;
nenhuma equivalência aqui acrescenta restrição ao enunciado original nem conta como baixa.
-/

namespace ATK.LEGI.Realizacoes

/-! ## (a) Transformação de Hadamard de quatro coordenadas -/

/-- O estado integral `𝔛 = (u, v, w, z)`. -/
@[ext] structure Quad (R : Type*) where
  u : R
  v : R
  w : R
  z : R

variable {R : Type*}

/-- `u = a−b+c−d`, `v = a+b−c−d`, `w = a−b−c+d`, `z = a+b+c+d`. -/
def had [CommRing R] (a b c d : R) : Quad R :=
  ⟨a - b + c - d, a + b - c - d, a - b - c + d, a + b + c + d⟩

theorem had_sq [CommRing R] (a b c d : R) :
    (had a b c d).u ^ 2 + (had a b c d).v ^ 2 + (had a b c d).w ^ 2 + (had a b c d).z ^ 2 =
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  simp only [had]; ring

/-- Inversa: `a = (u+v+w+z)/4`, `b = (−u+v−w+z)/4`, `c = (u−v−w+z)/4`, `d = (−u−v+w+z)/4`. -/
theorem had_inv [Field R] [CharZero R] (a b c d : R) :
    let X := had a b c d
    (X.u + X.v + X.w + X.z) / 4 = a ∧ (-X.u + X.v - X.w + X.z) / 4 = b ∧
      (X.u - X.v - X.w + X.z) / 4 = c ∧ (-X.u - X.v + X.w + X.z) / 4 = d := by
  simp only [had]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A anulação de uma coordenada não autoriza eliminar as demais: o estado nulo é só o da
origem. -/
theorem had_eq_zero_iff [Field R] [CharZero R] (a b c d : R) :
    had a b c d = ⟨0, 0, 0, 0⟩ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have h1 := had_inv a b c d
    simp only [h] at h1
    obtain ⟨ha, hb, hc, hd⟩ := h1
    exact ⟨by simpa using ha.symm, by simpa using hb.symm, by simpa using hc.symm,
      by simpa using hd.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp [had]

/-! ## (b) Involução, gerador conjugado e iteração -/

/-- Estado da LIER: expresso, oposição, complemento, interação, indeterminado, parâmetros. -/
structure Estado (α : Type*) where
  pos : α
  neg : α
  perp : α
  inter : α
  ind : α
  param : α

/-- `𝔍` troca expresso e oposição, preservando todos os demais componentes. -/
def J {α : Type*} (X : Estado α) : Estado α := ⟨X.neg, X.pos, X.perp, X.inter, X.ind, X.param⟩

theorem J_J {α : Type*} (X : Estado α) : J (J X) = X := rfl

theorem J_involutive {α : Type*} : Function.Involutive (J (α := α)) := J_J

/-- `𝔎 = 𝔍 ∘ 𝔊 ∘ 𝔍`, para qualquer involução `𝔍` e qualquer gerador `𝔊`. -/
def K {β : Type*} (J' G : β → β) : β → β := J' ∘ G ∘ J'

theorem K_iterate {β : Type*} {J' : β → β} (hJ : Function.Involutive J') (G : β → β) (n : ℕ) :
    (K J' G)^[n] = J' ∘ G^[n] ∘ J' := by
  induction n with
  | zero => funext x; simp [hJ x]
  | succ n ih =>
    rw [Function.iterate_succ, ih]
    funext x; simp [K, hJ (G (J' x))]

theorem K_sq {β : Type*} {J' : β → β} (hJ : Function.Involutive J') (G : β → β) :
    K J' G ∘ K J' G = J' ∘ (G ∘ G) ∘ J' := by
  have h := K_iterate hJ G 2
  simpa [Function.iterate_succ, Function.comp_assoc] using h

/-! ## (c) Realizações por folha -/

section RH
open Complex

/-- O quarteto `s₁ = A/B+it, s₂ = A/B−it, s₃ = (B−A)/B+it, s₄ = (B−A)/B−it` e os produtos
`s₁s₄, s₂s₃, s₂s₃, s₁s₄`. -/
noncomputable def rhState (A B t : ℝ) : Quad ℂ :=
  let s1 : ℂ := A / B + t * I
  let s2 : ℂ := A / B - t * I
  let s3 : ℂ := (B - A) / B + t * I
  let s4 : ℂ := (B - A) / B - t * I
  had (s1 * s4) (s2 * s3) (s2 * s3) (s1 * s4)

theorem rhState_eq (A B t : ℝ) (hB : B ≠ 0) :
    rhState A B t = ⟨0, 0, 4 * t * (B - 2 * A) / B * I,
      4 * (A * (B - A) / B ^ 2 + t ^ 2)⟩ := by
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  simp only [rhState, had]
  ext
  · ring
  · ring
  · field_simp; ring_nf <;> simp only [I_sq] <;> ring
  · field_simp; ring_nf <;> simp only [I_sq] <;> ring

theorem rh_w_cast (A B t : ℝ) (hB : B ≠ 0) :
    (rhState A B t).w = ((4 * t * (B - 2 * A) / B : ℝ) : ℂ) * I := by
  rw [rhState_eq A B t hB]; push_cast; ring

/-- `|A/B − 1/2| = |w|/(8|t|)` para `t ≠ 0`. -/
theorem rh_distance (A B t : ℝ) (hB : B ≠ 0) (ht : t ≠ 0) :
    |A / B - 1 / 2| = ‖(rhState A B t).w‖ / (8 * |t|) := by
  rw [rh_w_cast A B t hB, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    show A / B - 1 / 2 = (2 * A - B) / (2 * B) by field_simp, abs_div, abs_mul,
    abs_sub_comm (2 * A) B]
  have ht' : 0 < |t| := abs_pos.mpr ht
  have hB' : 0 < |B| := abs_pos.mpr hB
  norm_num
  field_simp
  ring

/-- `w = 0` exatamente nas duas famílias `t = 0` ou `B = 2A`. -/
theorem rh_w_zero_iff (A B t : ℝ) (hB : B ≠ 0) :
    (rhState A B t).w = 0 ↔ t = 0 ∨ B - 2 * A = 0 := by
  rw [rh_w_cast A B t hB, mul_eq_zero, or_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero,
    div_eq_zero_iff, or_iff_left hB, mul_eq_zero, mul_eq_zero]
  norm_num

/-- Coordenada residual normalizada da RH num ponto `s`: `w/(i t)` com `A/B = Re s`, isto é,
`4(1 − 2 Re s)`. -/
def rhResidual (s : ℂ) : ℝ := 4 * (1 - 2 * s.re)

/-- (d) RH ⟺ a coordenada residual se anula em todo zero não trivial. -/
theorem riemannHypothesis_iff_residual :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      rhResidual s = 0 := by
  unfold RiemannHypothesis rhResidual
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith

end RH

section BSD

/-- `a = r_a², b = r_a r_g, c = r_g², d = r_a r_g`. -/
def bsdState (ra rg : ℤ) : Quad ℤ := had (ra ^ 2) (ra * rg) (rg ^ 2) (ra * rg)

theorem bsdState_eq (ra rg : ℤ) :
    bsdState ra rg = ⟨(ra - rg) ^ 2, (ra - rg) * (ra + rg), (ra - rg) * (ra + rg), (ra + rg) ^ 2⟩ := by
  simp only [bsdState, had]; ext <;> ring

/-- O invariante `u z = v w`. -/
theorem bsd_invariant (ra rg : ℤ) :
    (bsdState ra rg).u * (bsdState ra rg).z = (bsdState ra rg).v * (bsdState ra rg).w := by
  rw [bsdState_eq]; ring

/-- `|Δ| = |v|/√z` quando `z > 0`. -/
theorem bsd_defect (ra rg : ℤ) (hz : 0 < (bsdState ra rg).z) :
    |((ra - rg : ℤ) : ℝ)| = |((bsdState ra rg).v : ℝ)| / Real.sqrt ((bsdState ra rg).z : ℝ) := by
  rw [bsdState_eq] at hz ⊢
  simp only at hz ⊢
  have hS : (ra + rg) ≠ 0 := by
    intro h; rw [h] at hz; norm_num at hz
  push_cast
  rw [show (((ra : ℝ) + rg) ^ 2) = |(ra : ℝ) + rg| ^ 2 by rw [sq_abs], Real.sqrt_sq (abs_nonneg _),
    abs_mul]
  have : |(ra : ℝ) + rg| ≠ 0 := by
    rw [abs_ne_zero]; exact_mod_cast hS
  field_simp

/-- Para postos naturais, `|v| < √z` força `Δ = 0`: em forma inteira, `v² < z ⇒ r_a = r_g`. -/
theorem bsd_force (ra rg : ℕ) (h : (bsdState ra rg).v ^ 2 < (bsdState ra rg).z) : ra = rg := by
  rw [bsdState_eq] at h
  simp only at h
  by_contra hne
  have hD : (ra : ℤ) - rg ≠ 0 := by
    intro h0; exact hne (by exact_mod_cast sub_eq_zero.mp h0)
  have h1 : 1 ≤ ((ra : ℤ) - rg) ^ 2 := by
    have := sq_pos_of_ne_zero hD
    omega
  have h2 : 0 ≤ ((ra : ℤ) + rg) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- A coordenada `v` se anula exatamente quando os postos coincidem. -/
theorem bsd_v_zero_iff (ra rg : ℕ) : (bsdState ra rg).v = 0 ↔ ra = rg := by
  rw [bsdState_eq]
  simp only
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · have : (ra : ℤ) = 0 ∧ (rg : ℤ) = 0 := by omega
      exact_mod_cast this.1.trans this.2.symm
  · intro h; subst h; simp

open ATK.Conditional.BSD in
/-- (d) BSD B6+O6 (posto) ⟺ a coordenada `v` se anula em toda curva. -/
theorem bsdRank_iff_residual (M : BSDModel.{u}) :
    BSDRank M ↔ ∀ E, (bsdState (M.analyticRank E) (M.rank E)).v = 0 := by
  unfold BSDRank
  exact forall_congr' fun E => (bsd_v_zero_iff _ _).symm

open ATK.Conditional.BSD in
/-- (d) BSD O6 ⟺ a coordenada `v` se anula em toda curva de posto analítico ≥ 2. -/
theorem rankOpen_iff_residual (M : BSDModel.{u}) :
    RankOpen M ↔ ∀ E, 2 ≤ M.analyticRank E → (bsdState (M.analyticRank E) (M.rank E)).v = 0 := by
  unfold RankOpen
  refine forall_congr' fun E => forall_congr' fun _ => ?_
  rw [bsd_v_zero_iff]; exact eq_comm

end BSD

section Sha

/-- Camadas `(a,b,c,d) = (h_k, h_{k+1}, h_{k+2}, h_{k+3})`, diferenças `x = a−b, y = b−c,
q = c−d, ℓ = d`. -/
theorem sha_state (a b c d : ℤ) :
    had a b c d = ⟨(a - b) + (c - d), (a - b) + 2 * (b - c) + (c - d), (a - b) - (c - d),
      4 * d + 3 * (c - d) + 2 * (b - c) + (a - b)⟩ := by
  simp only [had]; ext <;> ring

/-- Reconstrução inversa: `x = (u+w)/2`, `q = (u−w)/2`, `y = (v−u)/2`, `ℓ = (z−u−v+w)/4`. -/
theorem sha_reconstruct (a b c d : ℚ) :
    let X := had a b c d
    (X.u + X.w) / 2 = a - b ∧ (X.u - X.w) / 2 = c - d ∧ (X.v - X.u) / 2 = b - c ∧
      (X.z - X.u - X.v + X.w) / 4 = d := by
  simp only [had]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Estabilização num valor `ℓ`: três zeros exatos e `z = 4ℓ`. -/
theorem sha_stable (l : ℤ) : had l l l l = ⟨0, 0, 0, 4 * l⟩ := by
  simp only [had]; ext <;> ring

/-- Três zeros exatos não provam extinção: `u = v = w = 0` é estabilização; a extinção é
`z = 0` além disso. -/
theorem sha_extinct_iff (a b c d : ℤ) (h : (had a b c d).u = 0 ∧ (had a b c d).v = 0 ∧
    (had a b c d).w = 0) : (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ↔ (had a b c d).z = 0 := by
  simp only [had] at h ⊢
  omega

theorem sha_stabilization_not_extinction :
    ∃ a b c d : ℤ, (had a b c d).u = 0 ∧ (had a b c d).v = 0 ∧ (had a b c d).w = 0 ∧
      (had a b c d).z ≠ 0 :=
  ⟨1, 1, 1, 1, by simp [had]⟩

end Sha

section NS

/-- Derivadas das coordenadas: se `E_j' = −2ν D_j + T_j` e `ΣT = 0`, então
`u' = −2ν(D₁−D₂+D₃−D₄) + 2(T₁+T₃)`, `v' = −2ν(D₁+D₂−D₃−D₄) + 2(T₁+T₂)`,
`w' = −2ν(D₁−D₂−D₃+D₄) + 2(T₁+T₄)`, `z' = −2ν ΣD`. -/
theorem ns_derivs {E1 E2 E3 E4 : ℝ → ℝ} {t ν D1 D2 D3 D4 T1 T2 T3 T4 : ℝ}
    (h1 : HasDerivAt E1 (-2 * ν * D1 + T1) t) (h2 : HasDerivAt E2 (-2 * ν * D2 + T2) t)
    (h3 : HasDerivAt E3 (-2 * ν * D3 + T3) t) (h4 : HasDerivAt E4 (-2 * ν * D4 + T4) t)
    (hT : T1 + T2 + T3 + T4 = 0) :
    HasDerivAt (fun s => (had (E1 s) (E2 s) (E3 s) (E4 s)).u)
        (-2 * ν * (D1 - D2 + D3 - D4) + 2 * (T1 + T3)) t ∧
      HasDerivAt (fun s => (had (E1 s) (E2 s) (E3 s) (E4 s)).v)
        (-2 * ν * (D1 + D2 - D3 - D4) + 2 * (T1 + T2)) t ∧
      HasDerivAt (fun s => (had (E1 s) (E2 s) (E3 s) (E4 s)).w)
        (-2 * ν * (D1 - D2 - D3 + D4) + 2 * (T1 + T4)) t ∧
      HasDerivAt (fun s => (had (E1 s) (E2 s) (E3 s) (E4 s)).z)
        (-2 * ν * (D1 + D2 + D3 + D4)) t := by
  simp only [had]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ((h1.sub h2).add h3).sub h4 using 1; linarith
  · convert ((h1.add h2).sub h3).sub h4 using 1; linarith
  · convert ((h1.sub h2).sub h3).add h4 using 1; linarith
  · convert ((h1.add h2).add h3).add h4 using 1; linarith

/-- Transferência ilustrativa `(3, −2, 5, −6)`: soma nula, interações `(16, 2, −6, 0)`. -/
theorem ns_example : had (3 : ℤ) (-2) 5 (-6) = ⟨16, 2, -6, 0⟩ := by
  norm_num [had]

end NS

section PNP
open Filter Topology

/-- Se as quatro escalas convergem, as coordenadas convergem às coordenadas dos limites. -/
theorem had_tendsto {f1 f2 f3 f4 : ℕ → ℝ} {l1 l2 l3 l4 : ℝ}
    (h1 : Tendsto f1 atTop (𝓝 l1)) (h2 : Tendsto f2 atTop (𝓝 l2))
    (h3 : Tendsto f3 atTop (𝓝 l3)) (h4 : Tendsto f4 atTop (𝓝 l4)) :
    Tendsto (fun n => (had (f1 n) (f2 n) (f3 n) (f4 n)).u) atTop (𝓝 (had l1 l2 l3 l4).u) ∧
      Tendsto (fun n => (had (f1 n) (f2 n) (f3 n) (f4 n)).v) atTop (𝓝 (had l1 l2 l3 l4).v) ∧
      Tendsto (fun n => (had (f1 n) (f2 n) (f3 n) (f4 n)).w) atTop (𝓝 (had l1 l2 l3 l4).w) ∧
      Tendsto (fun n => (had (f1 n) (f2 n) (f3 n) (f4 n)).z) atTop (𝓝 (had l1 l2 l3 l4).z) := by
  simp only [had]
  exact ⟨((h1.sub h2).add h3).sub h4, ((h1.add h2).sub h3).sub h4,
    ((h1.sub h2).sub h3).add h4, ((h1.add h2).add h3).add h4⟩

/-- Regime polinomial: limites `(K, K, K, K)` dão `(0, 0, 0, 4K)`. -/
theorem pnp_poly_limit (K : ℝ) : had K K K K = ⟨0, 0, 0, 4 * K⟩ := by
  simp only [had]; ext <;> ring

/-- Regime exponencial normalizado: limites `(1, 2, 4, 8)` dão `(−5, −9, 3, 15)`. -/
theorem pnp_exp_limit : had (1 : ℝ) 2 4 8 = ⟨-5, -9, 3, 15⟩ := by
  simp only [had]; ext <;> norm_num

/-- `L(n) = log(1+R(n))/log(n+2)`. -/
noncomputable def growth (R : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (1 + R n) / Real.log (n + 2)

end PNP

section Hodge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `a = ‖ω_A+ω_R‖²`, `b = ‖ω_A−ω_R‖²`, `c = ‖ω_A‖²`, `d = ‖ω_R‖²`. -/
noncomputable def hodgeState (wA wR : E) : Quad ℝ :=
  had (‖wA + wR‖ ^ 2) (‖wA - wR‖ ^ 2) (‖wA‖ ^ 2) (‖wR‖ ^ 2)

theorem hodgeState_eq (wA wR : E) :
    let P := ‖wA‖ ^ 2
    let Q := ‖wR‖ ^ 2
    let C := inner ℝ wA wR
    hodgeState wA wR = ⟨4 * C + P - Q, P + Q, 4 * C - P + Q, 3 * P + 3 * Q⟩ := by
  simp only [hodgeState, had]
  have h1 := norm_add_sq_real wA wR
  have h2 := norm_sub_sq_real wA wR
  ext <;> simp only <;> rw [h1, h2] <;> ring

/-- `Q = (2v − u + w)/4` e `C = (u + w)/8`. -/
theorem hodge_recover (wA wR : E) :
    (2 * (hodgeState wA wR).v - (hodgeState wA wR).u + (hodgeState wA wR).w) / 4 = ‖wR‖ ^ 2 ∧
      ((hodgeState wA wR).u + (hodgeState wA wR).w) / 8 = inner ℝ wA wR := by
  rw [hodgeState_eq]; constructor <;> ring

/-- (d) Para `H = A ⊕ R` e `ω = ω_A + ω_R`: `ω ∈ A` ⟺ `2v − u + w = 0`. -/
theorem hodge_algebraic_iff_residual {A Rm : Submodule ℝ E} (hc : IsCompl A Rm)
    {wA wR : E} (hA : wA ∈ A) (hR : wR ∈ Rm) :
    wA + wR ∈ A ↔
      2 * (hodgeState wA wR).v - (hodgeState wA wR).u + (hodgeState wA wR).w = 0 := by
  have key : 2 * (hodgeState wA wR).v - (hodgeState wA wR).u + (hodgeState wA wR).w =
      4 * ‖wR‖ ^ 2 := by
    have := (hodge_recover wA wR).1; linarith
  rw [key]
  constructor
  · intro h
    have hRA : wR ∈ A := by simpa using A.sub_mem h hA
    have h0 : wR ∈ A ⊓ Rm := ⟨hRA, hR⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
    simp [h0]
  · intro h
    have : wR = 0 := by
      have : ‖wR‖ ^ 2 = 0 := by linarith
      simpa using this
    simpa [this] using hA

end Hodge

section YM

/-- Fatorações em `x = e^{-λ t}`: `(x, x², x³, x⁴) ↦ (x(1−x)(1+x²), x(1−x)(1+x)², x(1−x)²(1+x),
x(1+x)(1+x²))`. -/
theorem ym_factor (x : ℝ) :
    had x (x ^ 2) (x ^ 3) (x ^ 4) = ⟨x * (1 - x) * (1 + x ^ 2), x * (1 - x) * (1 + x) ^ 2,
      x * (1 - x) ^ 2 * (1 + x), x * (1 + x) * (1 + x ^ 2)⟩ := by
  simp only [had]; ext <;> ring

theorem ym_order (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    let X := had x (x ^ 2) (x ^ 3) (x ^ 4)
    X.w ≤ X.u ∧ X.u ≤ X.v ∧ 0 ≤ X.w ∧ X.v - X.u = 2 * x ^ 2 * (1 - x) ∧
      X.u - X.w = 2 * x ^ 3 * (1 - x) := by
  simp only [had]
  refine ⟨?_, ?_, ?_, by ring, by ring⟩
  · nlinarith [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (pow_nonneg h0 2) (sub_nonneg.mpr h1)]
  · have : x - x ^ 2 - x ^ 3 + x ^ 4 = x * (1 - x) ^ 2 * (1 + x) := by ring
    rw [this]; positivity

/-- Medida espectral finita `Σ_i ρ_i δ_{λ_i}` (pesos `ρ_i ≥ 0`), `F(t) = Σ ρ_i e^{-λ_i t}`. -/
noncomputable def specF {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, ρ i * Real.exp (-(lam i) * t)

/-- Estado YM: `(F(t), F(2t), F(3t), F(4t))`. -/
noncomputable def ymState {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) (t : ℝ) : Quad ℝ :=
  had (specF s ρ lam t) (specF s ρ lam (2 * t)) (specF s ρ lam (3 * t)) (specF s ρ lam (4 * t))

private theorem exp_pow (l t : ℝ) (k : ℕ) :
    Real.exp (-l * (k * t)) = Real.exp (-l * t) ^ k := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem ymState_terms {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) (t : ℝ) :
    ymState s ρ lam t = had (∑ i ∈ s, ρ i * Real.exp (-lam i * t))
      (∑ i ∈ s, ρ i * Real.exp (-lam i * t) ^ 2) (∑ i ∈ s, ρ i * Real.exp (-lam i * t) ^ 3)
      (∑ i ∈ s, ρ i * Real.exp (-lam i * t) ^ 4) := by
  simp only [ymState, specF]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, exp_pow]
  · rw [show (3 : ℝ) * t = ((3 : ℕ) : ℝ) * t by norm_num, exp_pow]
  · rw [show (4 : ℝ) * t = ((4 : ℕ) : ℝ) * t by norm_num, exp_pow]

/-- `v ≥ u ≥ w ≥ 0` para suporte em `[0, ∞)` e `t ≥ 0`. -/
theorem ym_spectral_order {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hlam : ∀ i ∈ s, 0 ≤ lam i) :
    (ymState s ρ lam t).w ≤ (ymState s ρ lam t).u ∧ (ymState s ρ lam t).u ≤ (ymState s ρ lam t).v ∧
      0 ≤ (ymState s ρ lam t).w := by
  rw [ymState_terms]
  simp only [had, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hx : ∀ i ∈ s, 0 ≤ Real.exp (-lam i * t) ∧ Real.exp (-lam i * t) ≤ 1 := fun i hi =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hlam i hi])⟩
  refine ⟨Finset.sum_le_sum fun i hi => ?_, Finset.sum_le_sum fun i hi => ?_,
    Finset.sum_nonneg fun i hi => ?_⟩
  all_goals
    obtain ⟨h0, h1⟩ := hx i hi
    have o := ym_order _ h0 h1
    simp only [had] at o
    have hr := hρ i hi
  · nlinarith [mul_le_mul_of_nonneg_left o.1 hr]
  · nlinarith [mul_le_mul_of_nonneg_left o.2.1 hr]
  · nlinarith [mul_nonneg hr o.2.2.1]

/-- Suporte em `[m, ∞)`: `u − w ≤ e^{-m t}(v − u)`. -/
theorem ym_gap_bound {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) {t m : ℝ} (ht : 0 ≤ t)
    (hm : 0 ≤ m) (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hlam : ∀ i ∈ s, m ≤ lam i) :
    (ymState s ρ lam t).u - (ymState s ρ lam t).w ≤
      Real.exp (-m * t) * ((ymState s ρ lam t).v - (ymState s ρ lam t).u) := by
  rw [ymState_terms]
  simp only [had, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  set x := Real.exp (-lam i * t)
  have h0 : 0 ≤ x := (Real.exp_pos _).le
  have hxm : x ≤ Real.exp (-m * t) := Real.exp_le_exp.mpr (by nlinarith [hlam i hi])
  have h1 : x ≤ 1 := hxm.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have hr := hρ i hi
  have e1 : ρ i * x - ρ i * x ^ 2 + ρ i * x ^ 3 - ρ i * x ^ 4 -
      (ρ i * x - ρ i * x ^ 2 - ρ i * x ^ 3 + ρ i * x ^ 4) = ρ i * (2 * x ^ 3 * (1 - x)) := by ring
  have k : 0 ≤ ρ i * (2 * x ^ 2 * (1 - x)) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hxm k]

/-- Cota superior da lacuna: se `u > w`, então `m ≤ (1/t)·log((v−u)/(u−w))`. -/
theorem ym_gap_upper {ι : Type*} (s : Finset ι) (ρ lam : ι → ℝ) {t m : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m) (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hlam : ∀ i ∈ s, m ≤ lam i)
    (hpos : (ymState s ρ lam t).w < (ymState s ρ lam t).u) :
    m ≤ (1 / t) * Real.log (((ymState s ρ lam t).v - (ymState s ρ lam t).u) /
      ((ymState s ρ lam t).u - (ymState s ρ lam t).w)) := by
  have hb := ym_gap_bound s ρ lam ht.le hm hρ hlam
  set A := (ymState s ρ lam t).u - (ymState s ρ lam t).w
  set Bv := (ymState s ρ lam t).v - (ymState s ρ lam t).u
  have hA : 0 < A := by simp only [A]; linarith
  have hB : 0 < Bv := by
    by_contra h
    push_neg at h
    nlinarith [Real.exp_pos (-m * t)]
  have h1 : Real.exp (m * t) ≤ Bv / A := by
    rw [le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (m * t)).le
    rw [← mul_assoc, ← Real.exp_add, show m * t + -m * t = 0 by ring, Real.exp_zero,
      one_mul] at this
    linarith
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ht]
  linarith

end YM

section Beal

/-- Estado `(X, Z, Y, 0)` com `X = A^p, Y = B^q, Z = C^r`. -/
def bealState (X Y Z : ℤ) : Quad ℤ := had X Z Y 0

theorem bealState_eq (X Y Z : ℤ) :
    bealState X Y Z = ⟨X + Y - Z, X + Z - Y, X - Z - Y, X + Y + Z⟩ := by
  simp only [bealState, had]; ext <;> ring

/-- Sob `X + Y = Z`: `(0, 2X, −2Y, 2Z)`, que recupera as três potências. -/
theorem beal_on_equation (X Y Z : ℤ) (h : X + Y = Z) :
    bealState X Y Z = ⟨0, 2 * X, -2 * Y, 2 * Z⟩ := by
  rw [bealState_eq]; ext <;> simp <;> omega

/-- (d) Beal ⟺ todo estado primitivo de expoentes > 2 com `u = 0` tem primo comum. -/
theorem beal_iff_residual :
    ATK.Conditional.Beal.BealConjecture ↔
      ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
        (bealState (a ^ x) (b ^ y) (c ^ z)).u = 0 →
          ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  unfold ATK.Conditional.Beal.BealConjecture
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [bealState_eq]
  simp only
  constructor
  · intro h hu
    apply h
    have : ((a ^ x + b ^ y : ℕ) : ℤ) = ((c ^ z : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro h he
    apply h
    have := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at this
    linarith

end Beal

end ATK.LEGI.Realizacoes

/-! ## Continuação (LEGI, 30/12 22:35): operador evolutivo, razões espectrais, energia de RH,
profundidade de Sha -/

namespace ATK.LEGI.Realizacoes

/-! ### §1 Operador evolutivo `𝒢_{α,β,γ,δ}` -/

/-- `𝒢(X) = (u + αvw, v + βwz, w + γzv, z + δuv)`. -/
def evo {R : Type*} [CommRing R] (α β γ δ : R) (X : Quad R) : Quad R :=
  ⟨X.u + α * X.v * X.w, X.v + β * X.w * X.z, X.w + γ * X.z * X.v, X.z + δ * X.u * X.v⟩

/-- A partir de `X₀ = (0, 2, 8, 18)`: `u₂ = α(32 + 72γ + 1152β + 5184βγ) = 16α(1 + BC)`,
com `B = 1 + 72β`, `C = 1 + 9γ/2`. -/
theorem evo_u2 (α β γ δ : ℚ) :
    (evo α β γ δ (evo α β γ δ ⟨0, 2, 8, 18⟩)).u = α * (32 + 72 * γ + 1152 * β + 5184 * β * γ) ∧
      (evo α β γ δ (evo α β γ δ ⟨0, 2, 8, 18⟩)).u =
        16 * α * (1 + (1 + 72 * β) * (1 + 9 / 2 * γ)) := by
  simp only [evo]; constructor <;> ring

/-- Para `α ≠ 0`, o cancelamento na segunda evolução equivale a `BC = −1`. -/
theorem evo_cancel_iff (α β γ δ : ℚ) (hα : α ≠ 0) :
    (evo α β γ δ (evo α β γ δ ⟨0, 2, 8, 18⟩)).u = 0 ↔ (1 + 72 * β) * (1 + 9 / 2 * γ) = -1 := by
  rw [(evo_u2 α β γ δ).2]
  constructor
  · intro h
    have : 1 + (1 + 72 * β) * (1 + 9 / 2 * γ) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (by linarith : α = 0) hα
      · exact h
    linarith
  · intro h; rw [h]; ring

/-- Parâmetros exatos `(1, 0, −4/9, 1/10)`: `X₁ = (16, 2, −8, 18)`, `X₂ = (0, 2, −24, 106/5)`. -/
theorem evo_exact :
    evo (1 : ℚ) 0 (-4 / 9) (1 / 10) ⟨0, 2, 8, 18⟩ = ⟨16, 2, -8, 18⟩ ∧
      evo (1 : ℚ) 0 (-4 / 9) (1 / 10) (evo 1 0 (-4 / 9) (1 / 10) ⟨0, 2, 8, 18⟩) =
        ⟨0, 2, -24, 106 / 5⟩ := by
  constructor <;> simp only [evo] <;> ext <;> norm_num

/-! ### §3 Razões espectrais genéticas (medida espectral finita) -/

section Razoes
open Filter Topology

variable {ι : Type*}

/-- `G_k = Σ c_i x_i^k`. Para `F(t) = Σ ρ_i e^{-λ_i t}`, `x_i = e^{-λ_i t}` e
`c_i = ρ_i (1 − x_i)`, isto é `G_k(t) = F(kt) − F((k+1)t)`. -/
noncomputable def gen (s : Finset ι) (c x : ι → ℝ) (k : ℕ) : ℝ := ∑ i ∈ s, c i * x i ^ k

theorem gen_eq_diff (s : Finset ι) (ρ lam : ι → ℝ) (t : ℝ) (k : ℕ) :
    gen s (fun i => ρ i * (1 - Real.exp (-lam i * t))) (fun i => Real.exp (-lam i * t)) k =
      specF s ρ lam (k * t) - specF s ρ lam ((k + 1) * t) := by
  simp only [gen, specF, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Real.exp (-lam i * (k * t)) = Real.exp (-lam i * t) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-lam i * ((k + 1) * t)) = Real.exp (-lam i * t) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2]; ring

/-- `D_k = G_k G_{k+2} − G_{k+1}² = ½ Σ_i Σ_j c_i c_j (x_i x_j)^k (x_i − x_j)²`. -/
theorem gen_det (s : Finset ι) (c x : ι → ℝ) (k : ℕ) :
    gen s c x k * gen s c x (k + 2) - gen s c x (k + 1) ^ 2 =
      (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, c i * c j * (x i * x j) ^ k * (x i - x j) ^ 2 := by
  have e : ∀ i j, c i * c j * (x i * x j) ^ k * (x i - x j) ^ 2 =
      (c i * x i ^ k * (c j * x j ^ (k + 2)) - c i * x i ^ (k + 1) * (c j * x j ^ (k + 1))) +
      (c j * x j ^ k * (c i * x i ^ (k + 2)) - c j * x j ^ (k + 1) * (c i * x i ^ (k + 1))) := by
    intro i j; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [show (∑ i ∈ s, ∑ j ∈ s, (c j * x j ^ k * (c i * x i ^ (k + 2)) -
        c j * x j ^ (k + 1) * (c i * x i ^ (k + 1)))) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * x i ^ k * (c j * x j ^ (k + 2)) -
        c i * x i ^ (k + 1) * (c j * x j ^ (k + 1))) from Finset.sum_comm]
  have hX : ∑ i ∈ s, ∑ j ∈ s, (c i * x i ^ k * (c j * x j ^ (k + 2)) -
        c i * x i ^ (k + 1) * (c j * x j ^ (k + 1))) =
      gen s c x k * gen s c x (k + 2) - gen s c x (k + 1) ^ 2 := by
    simp only [gen, sq, Finset.sum_mul_sum, Finset.sum_sub_distrib]
  rw [hX]; ring

theorem gen_det_nonneg (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) :
    gen s c x (k + 1) ^ 2 ≤ gen s c x k * gen s c x (k + 2) := by
  have h := gen_det s c x k
  have : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (x i * x j) ^ k * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      have := hc i hi; have := hc j hj; have := hx i hi; have := hx j hj; positivity
  nlinarith

/-- `Q_k = G_{k+1}/G_k` é monótona: `Q_k ≤ Q_{k+1}` quando `G_k, G_{k+1} > 0`. -/
theorem ratio_mono (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) (h0 : 0 < gen s c x k) (h1 : 0 < gen s c x (k + 1)) :
    gen s c x (k + 1) / gen s c x k ≤ gen s c x (k + 2) / gen s c x (k + 1) := by
  rw [div_le_div_iff₀ h0 h1]
  nlinarith [gen_det_nonneg s c x hc hx k]

/-- Recuperação exata: se `j₀` tem `c_{j₀} > 0` e `x_{j₀} > 0` máximo entre os átomos de
peso positivo (a menor frequência positiva), então `Q_k → x_{j₀}`. -/
theorem ratio_tendsto (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i) {j0 : ι} (hj : j0 ∈ s) (hcj : 0 < c j0) (hxj : 0 < x j0)
    (hmax : ∀ i ∈ s, 0 < c i → x i ≤ x j0) :
    Tendsto (fun k => gen s c x (k + 1) / gen s c x k) atTop (𝓝 (x j0)) := by
  set M := x j0
  let cs := ∑ i ∈ s, if x i = M then c i else 0
  have hcs : 0 < cs := by
    have hle : (fun i => if x i = M then c i else 0) j0 ≤ cs :=
      Finset.single_le_sum (f := fun i => if x i = M then c i else 0)
        (fun i hi => by split_ifs; exacts [hc i hi, le_rfl]) hj
    have h2 : (fun i => if x i = M then c i else 0) j0 = c j0 := by simp [M]
    linarith
  have hnorm : Tendsto (fun k => gen s c x k / M ^ k) atTop (𝓝 cs) := by
    have : (fun k => gen s c x k / M ^ k) = fun k => ∑ i ∈ s, c i * (x i / M) ^ k := by
      funext k; simp only [gen, Finset.sum_div, div_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [this]
    refine tendsto_finset_sum _ fun i hi => ?_
    by_cases hci : c i = 0
    · simp only [hci, zero_mul]
      split_ifs <;> exact tendsto_const_nhds
    · have hcp : 0 < c i := lt_of_le_of_ne (hc i hi) (Ne.symm hci)
      by_cases hxi : x i = M
      · simp only [hxi, div_self hxj.ne', one_pow, mul_one, if_pos rfl]
        exact tendsto_const_nhds
      · simp only [hxi, if_false]
        have hlt : x i < M := lt_of_le_of_ne (hmax i hi hcp) hxi
        have h0 : 0 ≤ x i / M := div_nonneg (hx i hi) hxj.le
        have h1 : x i / M < 1 := (div_lt_one hxj).mpr hlt
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (c i)
  have hnorm1 : Tendsto (fun k => gen s c x (k + 1) / M ^ (k + 1)) atTop (𝓝 cs) :=
    hnorm.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun k => M * ((gen s c x (k + 1) / M ^ (k + 1)) / (gen s c x k / M ^ k)))
      atTop (𝓝 (M * (cs / cs))) :=
    (hnorm1.div hnorm hcs.ne').const_mul M
  rw [div_self hcs.ne', mul_one] at hq
  refine hq.congr' (Eventually.of_forall fun k => ?_)
  have hMk : M ^ k ≠ 0 := pow_ne_zero _ hxj.ne'
  have hMk1 : M ^ (k + 1) ≠ 0 := pow_ne_zero _ hxj.ne'
  by_cases hg : gen s c x k = 0
  · simp [hg]
  · field_simp
    ring

/-- Forma espectral: com `x_i = e^{-λ_i t}` (`t > 0`), a menor frequência positiva `m = λ_{j₀}`
é recuperada exatamente por `m = −(1/t)·log(lim Q_k)`. -/
theorem gap_recovered (t m : ℝ) (ht : 0 < t) {L : ℝ} (hL : L = Real.exp (-m * t)) :
    m = -(1 / t) * Real.log L := by
  rw [hL, Real.log_exp]; field_simp

/-- Ligação com `YMConstanteOtima`: a taxa recuperada é exata (cotas superior e inferior em
`x_{j₀}^k`), e todo peso polinomial `(1+k)^N` custa exatamente `K(N, δ)` sobre ela. -/
theorem gen_exact_rate (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i) {j0 : ι} (hj : j0 ∈ s) (hxj : 0 < x j0)
    (hmax : ∀ i ∈ s, 0 < c i → x i ≤ x j0) (k : ℕ) :
    c j0 * x j0 ^ k ≤ gen s c x k ∧ gen s c x k ≤ gen s c x 0 * x j0 ^ k := by
  constructor
  · exact Finset.single_le_sum (f := fun i => c i * x i ^ k)
      (fun i hi => mul_nonneg (hc i hi) (pow_nonneg (hx i hi) _)) hj
  · simp only [gen, pow_zero, mul_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases (hc i hi).eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i hi) (hmax i hi h) k) (hc i hi)

theorem gen_polynomial_weight (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i) {j0 : ι} (hj : j0 ∈ s)
    (hmax : ∀ i ∈ s, 0 < c i → x i ≤ x j0) {m t r : ℝ} (hxm : x j0 = Real.exp (-m * t))
    (hr : r < m * t) (N k : ℕ) :
    (1 + (k : ℝ)) ^ N * gen s c x k ≤
      ATK.YMConstanteOtima.optimalConstant N (m * t - r) * gen s c x 0 * Real.exp (-(r * k)) := by
  have hxj : 0 < x j0 := by rw [hxm]; exact Real.exp_pos _
  have hup := (gen_exact_rate s c x hc hx hj hxj hmax k).2
  have hpow : x j0 ^ k = Real.exp (-(m * t) * k) := by
    rw [hxm, ← Real.exp_nat_mul]; congr 1; ring
  have h1 := ATK.YMConstanteOtima.optimal_absorb N (sub_pos.mpr hr) (Nat.cast_nonneg k)
  have hg0 : 0 ≤ gen s c x 0 := Finset.sum_nonneg fun i hi => by simpa using hc i hi
  have hgk : 0 ≤ gen s c x k :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (pow_nonneg (hx i hi) _)
  calc (1 + (k : ℝ)) ^ N * gen s c x k
      ≤ (ATK.YMConstanteOtima.optimalConstant N (m * t - r) * Real.exp ((m * t - r) * k)) *
          (gen s c x 0 * Real.exp (-(m * t) * k)) := by
        rw [← hpow]
        exact mul_le_mul h1 hup hgk ((pow_nonneg (by positivity) N).trans h1)
    _ = ATK.YMConstanteOtima.optimalConstant N (m * t - r) * gen s c x 0 *
          Real.exp (-(r * k)) := by
        rw [show ATK.YMConstanteOtima.optimalConstant N (m * t - r) * Real.exp ((m * t - r) * k) *
            (gen s c x 0 * Real.exp (-(m * t) * k)) =
            ATK.YMConstanteOtima.optimalConstant N (m * t - r) * gen s c x 0 *
              (Real.exp ((m * t - r) * k) * Real.exp (-(m * t) * k)) by ring, ← Real.exp_add]
        congr 2; ring

end Razoes

/-! ### §4 Energia integral da RH (propriedade do polinômio, não de ζ) -/

section Energia
open Complex

/-- `ℰ(h,t) = 64t²h² + (1 + 4t² − 4h²)²`. -/
def energia (h t : ℝ) : ℝ := 64 * t ^ 2 * h ^ 2 + (1 + 4 * t ^ 2 - 4 * h ^ 2) ^ 2

theorem energia_expand (h t : ℝ) :
    energia h t = (1 + 4 * t ^ 2) ^ 2 + (32 * t ^ 2 - 8) * h ^ 2 + 16 * h ^ 4 := by
  unfold energia; ring

/-- `ℰ(h,t) = 16|s(1−s)|²` com `s = 1/2 + h + it`. -/
theorem energia_eq_normSq (h t : ℝ) :
    energia h t = 16 * Complex.normSq ((1 / 2 + h + t * I) * (1 - (1 / 2 + h + t * I))) := by
  unfold energia
  rw [Complex.normSq_apply]
  simp
  ring

theorem energia_deriv (h t : ℝ) :
    HasDerivAt (fun h => energia h t) (16 * h * (4 * t ^ 2 - 1 + 4 * h ^ 2)) h := by
  have : (fun h => energia h t) = fun h => (1 + 4 * t ^ 2) ^ 2 + (32 * t ^ 2 - 8) * h ^ 2 +
      16 * h ^ 4 := by funext h; exact energia_expand h t
  rw [this]
  have := ((hasDerivAt_pow 2 h).const_mul (32 * t ^ 2 - 8)).const_add ((1 + 4 * t ^ 2) ^ 2) |>.add
    ((hasDerivAt_pow 4 h).const_mul 16)
  convert this using 1; push_cast; ring

/-- Pontos estacionários: `h = 0` ou `h² = 1/4 − t²`. -/
theorem energia_stationary (h t : ℝ) :
    16 * h * (4 * t ^ 2 - 1 + 4 * h ^ 2) = 0 ↔ h = 0 ∨ h ^ 2 = 1 / 4 - t ^ 2 := by
  constructor
  · intro e
    rcases mul_eq_zero.mp e with e | e
    · left; linarith
    · right; linarith
  · rintro (e | e) <;> [simp [e]; (rw [show 4 * t ^ 2 - 1 + 4 * h ^ 2 = 0 by linarith]; ring)]

/-- Para `|t| > 1/2`, `h = 0` é o mínimo horizontal único. -/
theorem energia_min_unique (h t : ℝ) (ht : 1 / 4 < t ^ 2) (hh : h ≠ 0) :
    energia 0 t < energia h t := by
  rw [energia_expand, energia_expand]
  have : 0 < h ^ 2 := by positivity
  nlinarith [pow_pos this 2]

theorem energia_second_deriv_pos (h t : ℝ) (ht : 1 / 4 < t ^ 2) :
    0 < 64 * t ^ 2 - 16 + 192 * h ^ 2 := by nlinarith [sq_nonneg h]

end Energia

/-! ### §5 Profundidade aritmética de Sha pelas razões espectrais -/

/-- Camadas `h_{p,k}` extintas depois de `K` (`h_K > 0`), frequências `1/k`, pesos
`h_k 2^{-k}`: a razão converge a `e^{-t/K}`, e `K = −t / log(lim Q)`. -/
theorem sha_depth_tendsto (hk : ℕ → ℝ) (K : ℕ) (hK : 0 < K) (hpos : 0 < hk K)
    (hnn : ∀ k, 0 ≤ hk k) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun j => gen (Finset.Icc 1 K)
        (fun k => hk k * (2 : ℝ)⁻¹ ^ k * (1 - Real.exp (-(1 / (k : ℝ)) * t)))
        (fun k => Real.exp (-(1 / (k : ℝ)) * t)) (j + 1) /
      gen (Finset.Icc 1 K)
        (fun k => hk k * (2 : ℝ)⁻¹ ^ k * (1 - Real.exp (-(1 / (k : ℝ)) * t)))
        (fun k => Real.exp (-(1 / (k : ℝ)) * t)) j)
      Filter.atTop (nhds (Real.exp (-(1 / (K : ℝ)) * t))) := by
  have hexp : ∀ k : ℕ, 1 ≤ k → Real.exp (-(1 / (k : ℝ)) * t) < 1 := by
    intro k hk1
    have hk1' : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : 0 < 1 / (k : ℝ) := by positivity
    have h2 : -(1 / (k : ℝ)) * t < 0 := by nlinarith
    exact Real.exp_lt_one_iff.mpr h2
  have hc : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ hk k * (2 : ℝ)⁻¹ ^ k * (1 - Real.exp (-(1 / (k : ℝ)) * t)) := by
    intro k hk'
    have h3 := hexp k (Finset.mem_Icc.mp hk').1
    have h4 : 0 ≤ 1 - Real.exp (-(1 / (k : ℝ)) * t) := by linarith
    exact mul_nonneg (mul_nonneg (hnn k) (by positivity)) h4
  refine ratio_tendsto _ _ _ hc (fun k _ => (Real.exp_pos _).le)
    (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) ?_ (Real.exp_pos _) ?_
  · have h3 := hexp K hK
    have h4 : 0 < 1 - Real.exp (-(1 / (K : ℝ)) * t) := by linarith
    exact mul_pos (mul_pos hpos (by positivity)) h4
  · intro k hk' _
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk').1
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.mp hk').2
    apply Real.exp_le_exp.mpr
    have : 1 / (K : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le (by linarith) hkK
    nlinarith

theorem sha_depth_recovered (K : ℕ) (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    (K : ℝ) = -t / Real.log (Real.exp (-(1 / (K : ℝ)) * t)) := by
  rw [Real.log_exp]
  have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

end ATK.LEGI.Realizacoes
