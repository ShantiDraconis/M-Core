import ATK.Pares313_20261231

-- Serve a: rh (cruzamento dos pares de janelas do #313). Janelas = hipóteses numéricas nomeadas. Sem baixa.

/-! # RH: a cadeia completa das janelas do #313

O cruzamento real dos 46 pares de COMPOSIÇÃO do #313 (#522): janelas adjacentes compõem. Aqui a composição vira um
teorema único para listas, nos dois sentidos, e é instanciada com as 45 fronteiras do repositório de origem
(Platt–Trudgian 3 000 175 332 800, janela Arb, `JC` = linha #1, e as 42 janelas `b`…`aq` lidas de
`ClayRiemannProof/Continuacao.lean`, contíguas):

* `rhate_de_cadeia`, `cadeia_de_rhate`, `rhate_iff_cadeia` (listas ordenadas, ponto inicial ≥ 0);
* `rh_ate_aq`: `RHateSup 3000175332800 ∧ janelas ⇔ RHateSup 3000209302471`;
* contagem: `N a b = #Janela a b`, `N_add` (aditiva em janelas adjacentes finitas) e `contagem_quatro_faixas`
  (linhas #1420–#1426: 513596 + 513596 + 513595 + 513596 = 2054383 em `(…342 471,5; …822 471,5]`).

O modelo é `ATK.ZetaSimetria.Z`; o transporte das definições do clay-riemann-proof para este modelo não está
estabelecido, e as janelas continuam hipóteses (certificados Arb fora do kernel).
-/

namespace ATK.RHCadeia
open ATK.RHJanelas

/-- Cada par consecutivo da lista está na reta. -/
def Cadeia : List ℝ → Prop
  | a :: b :: t => NaReta a b ∧ Cadeia (b :: t)
  | _ => True

theorem rhate_de_cadeia : ∀ (l : List ℝ) (T : ℝ), RHateSup T → Cadeia (T :: l) →
    RHateSup ((T :: l).getLast (List.cons_ne_nil _ _))
  | [], _, h, _ => h
  | b :: t, T, h, ⟨hab, hc⟩ => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact rhate_de_cadeia t b (rhate_estende h hab) hc

theorem cadeia_de_rhate : ∀ (l : List ℝ) (T : ℝ), 0 ≤ T → List.IsChain (· ≤ ·) (T :: l) →
    RHateSup ((T :: l).getLast (List.cons_ne_nil _ _)) → RHateSup T ∧ Cadeia (T :: l)
  | [], _, _, _, h => ⟨h, trivial⟩
  | b :: t, T, h0, hch, h => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h
    have hTb : T ≤ b := (List.isChain_cons_cons.1 hch).1
    have ih := cadeia_de_rhate t b (h0.trans hTb) (List.isChain_cons_cons.1 hch).2 h
    exact ⟨rhate_mono hTb ih.1, naReta_of_rhate h0 ih.1, ih.2⟩

theorem rhate_iff_cadeia (l : List ℝ) (T : ℝ) (h0 : 0 ≤ T) (hch : List.IsChain (· ≤ ·) (T :: l)) :
    (RHateSup T ∧ Cadeia (T :: l)) ↔ RHateSup ((T :: l).getLast (List.cons_ne_nil _ _)) :=
  ⟨fun ⟨h, hc⟩ => rhate_de_cadeia l T h hc, cadeia_de_rhate l T h0 hch⟩

/-- As 45 fronteiras: Platt–Trudgian, Arb, JC (linha #1) e as janelas b…aq. -/
def fronteiras : List ℝ := [3000175332800, 3000175342471, 3000175822471, 3000177742471, 3000180142471, 3000181222471, 3000181942471, 3000182662471, 3000183382471, 3000184102471, 3000184822471, 3000185542471, 3000186262471, 3000186982471, 3000187702471, 3000188422471, 3000189142471, 3000189862471, 3000190582471, 3000191302471, 3000192022471, 3000192742471, 3000193462471, 3000194182471, 3000194902471, 3000195622471, 3000196342471, 3000197062471, 3000197782471, 3000198502471, 3000199222471, 3000199942471, 3000200662471, 3000201382471, 3000202102471, 3000202822471, 3000203542471, 3000204262471, 3000204982471, 3000205702471, 3000206422471, 3000207142471, 3000207862471, 3000208582471, 3000209302471]

theorem fronteiras_ordenadas : List.IsChain (· ≤ ·) fronteiras := by
  simp only [fronteiras, List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num

/-- **RH até 3 000 209 302 471 ⇔ Platt–Trudgian ∧ as 44 janelas** (equivalência; janelas = hipóteses). -/
theorem rh_ate_aq : (RHateSup 3000175332800 ∧ Cadeia fronteiras) ↔ RHateSup 3000209302471 := by
  have h := rhate_iff_cadeia fronteiras.tail 3000175332800 (by norm_num) fronteiras_ordenadas
  simpa [fronteiras] using h

/-! ## Contagem aditiva -/

noncomputable def N (a b : ℝ) : ℕ := (Janela a b).ncard

theorem janela_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Janela a c = Janela a b ∪ Janela b c := by
  ext s
  simp only [Janela, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hz, h1, h2⟩
    by_cases hb : s.im ≤ b
    · exact Or.inl ⟨hz, h1, hb⟩
    · exact Or.inr ⟨hz, lt_of_not_ge hb, h2⟩
  · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
    · exact ⟨hz, h1, le_trans h2 hbc⟩
    · exact ⟨hz, lt_of_le_of_lt hab h1, h2⟩

theorem janela_disjoint (a b c : ℝ) : Disjoint (Janela a b) (Janela b c) := by
  rw [Set.disjoint_left]
  rintro s ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h2 (not_le.mpr h1)

theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : (Janela a b).Finite)
    (h2 : (Janela b c).Finite) : N a c = N a b + N b c := by
  unfold N; rw [janela_union hab hbc]; exact Set.ncard_union_eq (janela_disjoint a b c) h1 h2

/-- Linhas #1420–#1426 compostas: contagem na faixa unida. -/
theorem contagem_quatro_faixas
    (f1 : (Janela 3000175342471.5 3000175462471.5).Finite)
    (f2 : (Janela 3000175462471.5 3000175582471.5).Finite)
    (f3 : (Janela 3000175582471.5 3000175702471.5).Finite)
    (f4 : (Janela 3000175702471.5 3000175822471.5).Finite)
    (h1 : N 3000175342471.5 3000175462471.5 = 513596) (h2 : N 3000175462471.5 3000175582471.5 = 513596)
    (h3 : N 3000175582471.5 3000175702471.5 = 513595) (h4 : N 3000175702471.5 3000175822471.5 = 513596) :
    N 3000175342471.5 3000175822471.5 = 2054383 := by
  have e12 : Janela 3000175342471.5 3000175582471.5 = _ := janela_union (b := 3000175462471.5) (by norm_num) (by norm_num)
  have f12 : (Janela 3000175342471.5 3000175582471.5).Finite := e12 ▸ f1.union f2
  have e123 : Janela 3000175342471.5 3000175702471.5 = _ := janela_union (b := 3000175582471.5) (by norm_num) (by norm_num)
  have f123 : (Janela 3000175342471.5 3000175702471.5).Finite := e123 ▸ f12.union f3
  rw [N_add (b := 3000175702471.5) (by norm_num) (by norm_num) f123 f4,
    N_add (b := 3000175582471.5) (by norm_num) (by norm_num) f12 f3,
    N_add (b := 3000175462471.5) (by norm_num) (by norm_num) f1 f2, h1, h2, h3, h4]

#print axioms rhate_de_cadeia
#print axioms cadeia_de_rhate
#print axioms rhate_iff_cadeia
#print axioms fronteiras_ordenadas
#print axioms rh_ate_aq
#print axioms N_add
#print axioms contagem_quatro_faixas
end ATK.RHCadeia
