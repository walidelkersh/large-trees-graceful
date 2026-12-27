import LargeTrees.LongChains.Placement.Windows
import LargeTrees.LongChains.Rows.LabelVectors

/-!
# Classes 3/4: from spread rows to families on all scales

`Fam`: a family of rows on one scale `b` with independent requests and spread laws, together with the slots `X₀` it may use, their availability and the only analytic condition: the load of
every slot is at most its availability. `Fam.sys` turns it into a `Sys`. `Fam.Done`: conclusion in terms of slots `Fin 4 × Fin H`, with the number of requests in the windows `W i`.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- A family of rows on the trials `P`. -/
structure Fam {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (H n r : ℕ) (c p₀ b : ℝ) where
  R : Type
  J : Type
  Req : Type
  fR : Fintype R
  fJ : Fintype J
  dJ : DecidableEq J
  fQ : Fintype Req
  f : R → Req → Rq J
  p : R → Law (J → Fin H)
  cls : R → Fin n
  W : Fin n → Fin 4 × Fin H → Prop
  X₀ : Finset (Fin 4 × Fin H)
  av : Fin 4 × Fin H → (I → A) → Prop
  tx : Fin 4 × Fin H → Finset I
  px : Fin 4 × Fin H → ℝ
  cR : (Fintype.card R : ℝ) ≤ r*b
  cX : (X₀.card : ℝ) ≤ r*b
  cQ : Fintype.card Req ≤ r
  p0 : ∀ x ∈ X₀, p₀ ≤ px x
  p1 : ∀ x ∈ X₀, px x ≤ 1
  dep : ∀ x ∈ X₀, Depends (tx x) fun ω => ch (av x ω)
  mn : ∀ x ∈ X₀, mean (product P) (fun ω => ch (av x ω)) = px x
  txc : ∀ x ∈ X₀, (tx x).card ≤ r
  few : ∀ t, (X₀.filter fun x => t ∈ tx x).card ≤ r
  ind : ∀ ρ, Rq.Indep (f ρ)
  spr : ∀ ρ, Spread c (c/b) (p ρ)
  sup : ∀ ρ q, pr (p ρ) (fun ω => ∃ x ∉ X₀, (f ρ q).slot ω = some x) ≤ c/b
  cap : ∀ x ∈ X₀, ∑ ρ, ∑ q, pr (p ρ) (fun ω => (f ρ q).slot ω = some x) ≤ px x

attribute [instance] Fam.fR Fam.fJ Fam.dJ Fam.fQ

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ}

/-- Union bound over a finite type. -/
theorem pr_exists {Ω T : Type} [Fintype Ω] [Fintype T] (p : Law Ω) (Q : T → Ω → Prop) : pr p (fun ω => ∃ t, Q t ω) ≤ ∑ t, pr p (Q t) := by
  unfold pr
  rw [← mean_sum]
  refine mono p fun ω => ?_
  by_cases h : ∃ t, Q t ω
  · obtain ⟨t, ht⟩ := h
    rw [ch_of ⟨t, ht⟩, ← ch_of ht]
    exact single_le_sum (f := fun t => ch (Q t ω)) (fun t _ => ch_nn _) (mem_univ t)
  · rw [ch_not h]; exact sum_nonneg fun t _ => ch_nn _

namespace Fam
variable (D : Fam P H n r c p₀ b)

/-- Slot of a request, if allowed. -/
noncomputable def sl (ρ : D.R) (q : D.Req) (ω : D.J → Fin H) : Option {x // x ∈ D.X₀} :=
  match (D.f ρ q).slot ω with
  | some x => if h : x ∈ D.X₀ then some ⟨x, h⟩ else none
  | none => none

theorem sl_some {ρ : D.R} {q : D.Req} {ω : D.J → Fin H} {x : {x // x ∈ D.X₀}} : D.sl ρ q ω = some x ↔ (D.f ρ q).slot ω = some x.1 := by
  unfold sl
  rcases h : (D.f ρ q).slot ω with _ | y
  · simp
  · by_cases h1 : y ∈ D.X₀
    · simp only [dif_pos h1, Option.some.injEq, Subtype.ext_iff]
    · simp only [dif_neg h1, Option.some.injEq]
      exact ⟨fun h => by simp at h, fun h => absurd (h ▸ x.2) h1⟩

/-- Bad outcomes: a bad length or a forbidden slot. -/
def bad (ρ : D.R) (ω : D.J → Fin H) : Prop := ∃ q, (D.f ρ q).bad ω ∨ ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x

/-- Labels and their distances to fixed labels: the distances are seldom `H` or more, the two slots seldom use the same trials, and a pair of slots has total weight at most `z`. -/
def Tame (z : ℝ) : Prop :=
  (∀ ρ, pr (D.p ρ) (fun ω => ∃ q q', (D.f ρ q).Tie (D.f ρ q') ∧ ∃ x ∈ D.X₀, ∃ y ∈ D.X₀, (D.f ρ q).slot ω = some x ∧ (D.f ρ q').slot ω = some y ∧ ¬ Disjoint (D.tx x) (D.tx y)) ≤ r^3*c^3/b) ∧
  (∀ ρ q i σ e, D.f ρ q = .fix i σ e → pr (D.p ρ) (fun ω => H ≤ fxl i σ e ω) ≤ c/b) ∧
  ∀ x y, ∑ ρ, pr (D.p ρ) (fun ω => ∃ q q', (D.f ρ q).Tie (D.f ρ q') ∧ (D.f ρ q).slot ω = some x ∧ (D.f ρ q').slot ω = some y) ≤ z

variable {D} in
theorem bad_le {z : ℝ} (ht : D.Tame z) (hb : 0 < b) (hc : 1 ≤ c) (ρ : D.R) : pr (D.p ρ) (D.bad ρ) ≤ 5*r*c^2/b := by
  have h0 (q : D.Req) : pr (D.p ρ) (fun ω => (D.f ρ q).bad ω ∨ ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x) ≤ c*(5*(c/b)) := by
    have h1 : pr (D.p ρ) (D.f ρ q).bad ≤ c*(4*(c/b)) := by
      by_cases hn : ∀ i σ e, D.f ρ q ≠ .fix i σ e
      · exact (D.spr ρ).bad (by positivity) (D.ind ρ) q hn
      · push_neg at hn
        obtain ⟨i, σ, e, hq⟩ := hn
        have g1 := (D.spr ρ).fl_eq i σ e 0
        have g2 := ht.2.1 ρ q i σ e hq
        have g3 : c/b ≤ c*(c/b) := le_mul_of_one_le_left (by positivity) hc
        rw [hq]
        refine (pr_or (fun ω => fxl i σ e ω = 0) fun ω => H ≤ fxl i σ e ω).trans ?_
        nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by positivity : 0 ≤ c/b)]
    have h2 := D.sup ρ q
    have h4 : c/b ≤ c*(c/b) := le_mul_of_one_le_left (by positivity) hc
    have h3 : pr (D.p ρ) (fun ω => (D.f ρ q).bad ω ∨ ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x) ≤ pr (D.p ρ) (D.f ρ q).bad + pr (D.p ρ) (fun ω => ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x) := by
      unfold pr
      rw [← RandomTree.Colour.add]
      refine mono _ fun ω => ?_
      by_cases h4 : (D.f ρ q).bad ω
      · rw [ch_of h4]; exact (ch_le _).trans (le_add_of_nonneg_right (ch_nn _))
      · by_cases h5 : ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x
        · obtain ⟨x, h6, h7⟩ := h5
          rw [ch_of (show ∃ x ∉ D.X₀, (D.f ρ q).slot ω = some x from ⟨x, h6, h7⟩)]; exact (ch_le _).trans (le_add_of_nonneg_left (ch_nn _))
        · rw [ch_not (not_or.2 ⟨h4, h5⟩)]; exact add_nonneg (ch_nn _) (ch_nn _)
    linarith
  refine (pr_exists _ _).trans ((sum_le_sum fun q _ => h0 q).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card D.Req : ℝ) ≤ r := Nat.cast_le.2 D.cQ
  calc (Fintype.card D.Req : ℝ) * (c*(5*(c/b))) ≤ r * (c*(5*(c/b))) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- No fixed labels. -/
def Free : Prop := ∀ ρ q i σ e, D.f ρ q ≠ .fix i σ e

variable {D} in
theorem tame_of {z : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (hc : 1 ≤ c) (h : D.Free) : D.Tame z := by
  have h1 : ∀ ρ q q', ¬ (D.f ρ q).Tie (D.f ρ q') := fun ρ q q' ht => by
    rcases ht.fix with ⟨_, _, _, _, -, h2⟩ | ⟨_, _, _, _, h2, -⟩ <;> exact h _ _ _ _ _ h2
  have h2 (ρ : D.R) {Q : (D.J → Fin H) → Prop} (hQ : ∀ ω, ¬ Q ω) : pr (D.p ρ) Q = 0 := (congrArg _ (funext fun ω => ch_not (hQ ω))).trans (constant _ _)
  refine ⟨fun ρ => ?_, fun ρ q i σ e he => absurd he (h ρ q i σ e), fun x y => ?_⟩
  · rw [h2 ρ fun ω ⟨q, q', ht, _⟩ => h1 ρ q q' ht]; positivity
  · exact (sum_eq_zero fun ρ _ => h2 ρ fun ω ⟨q, q', ht, _⟩ => h1 ρ q q' ht).trans_le hz

/-- **The family as a system.** -/
noncomputable def sys (hb : 0 < b) (hc : 1 ≤ c) (hr : 1 ≤ r) {z : ℝ} (ht : D.Tame z) : Sys P n r (5*r^3*c^3) p₀ z b where
  R := D.R
  Req := D.Req
  X := {x // x ∈ D.X₀}
  Ω := D.J → Fin H
  fR := inferInstance
  fQ := inferInstance
  fX := inferInstance
  fΩ := inferInstance
  ℓ := D.p
  sl := D.sl
  bd := D.bad
  cls := D.cls
  av x := D.av x.1
  tx x := D.tx x.1
  px x := D.px x.1
  cR := D.cR
  cX := by rw [Fintype.card_coe]; exact D.cX
  cQ := D.cQ
  p0 x := D.p0 _ x.2
  p1 x := D.p1 _ x.2
  dep x := D.dep _ x.2
  mn x := D.mn _ x.2
  txc x := D.txc _ x.2
  few t := (card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_filter.2 ⟨x.2, (mem_filter.1 (mem_coe.1 hx)).2⟩)) Subtype.val_injective.injOn).trans (D.few t)
  bad ρ := (bad_le ht hb hc ρ).trans (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hr) (by norm_num)) (by norm_num)) (pow_le_pow_right₀ hc (by norm_num)) (by positivity) (by positivity)) hb.le)
  one ρ q x := by
    simp only [D.sl_some]
    refine ((D.spr ρ).one (by positivity) (D.ind ρ) q x.1).trans ?_
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : c^2 ≤ c^3 := pow_le_pow_right₀ hc (by norm_num)
    have h3 : c^3 ≤ r^3*c^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1)
    rw [show c*(2*(c/b)) = 2*c^2/b by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg c]) hb.le
  tie ρ q q' := (D.f ρ q).Tie (D.f ρ q')
  tv ρ q q' ω x h h1 h2 := by
    rw [D.sl_some] at h1 h2
    have key : ∀ {k i σ e}, (Rq.lab k i : Rq D.J).slot ω = some x.1 → (Rq.fix i σ e).slot ω ≠ some x.1 := fun {k i σ e} g1 g2 => by
      have g3 := congrArg Prod.fst (Option.some.inj g1)
      unfold Rq.slot at g2; dsimp only at g2
      split_ifs at g2
      have g4 := congrArg Prod.fst (Option.some.inj g2)
      have := congrArg Fin.val (g3.trans g4.symm); have := k.2; simp at *; omega
    rcases h.fix with ⟨_, _, _, _, h3, h4⟩ | ⟨_, _, _, _, h3, h4⟩ <;> rw [h3] at h1 <;> rw [h4] at h2
    · exact key h1 h2
    · exact key h2 h1
  tc ρ := by
    refine ((pr_mono fun ω h => ?_).trans (ht.1 ρ)).trans (div_le_div_of_nonneg_right (by have : 0 ≤ (r:ℝ)^3*c^3 := by positivity
                                                                                          linarith) hb.le)
    obtain ⟨q, q', h1, x, y, h2, h3, h4⟩ := h
    exact ⟨q, q', h1, x.1, x.2, y.1, y.2, D.sl_some.1 h2, D.sl_some.1 h3, h4⟩
  tl x y := by simp only [D.sl_some]; exact ht.2.2 x.1 y.1
  two ρ q q' x y hq hn := by
    simp only [D.sl_some]
    refine ((D.spr ρ).two (by positivity) (D.ind ρ) hq hn x.1 y.1).trans ?_
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h3 : c^3 ≤ r^3*c^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1)
    rw [show c*(4*(c/b)^2) = 4*c^3/b^2 by ring]
    exact div_le_div_of_nonneg_right (by have : 0 ≤ c^3 := by positivity
                                         linarith) (by positivity)
  cap x := by simp only [D.sl_some]; exact D.cap _ x.2

/-- Number of requests of a row in the window `W i`. -/
noncomputable def col (i : Fin n) (ρ : D.R) (ω : D.J → Fin H) : ℝ := ∑ q, ch (∃ x, (D.f ρ q).slot ω = some x ∧ D.W i x)

theorem col_nn (i ρ ω) : 0 ≤ D.col i ρ ω := sum_nonneg fun _ _ => ch_nn _
theorem col_le (i ρ ω) : D.col i ρ ω ≤ r :=
  (sum_le_sum fun _ _ => ch_le _).trans (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact Nat.cast_le.2 D.cQ)
theorem mean_col (i ρ) : mean (D.p ρ) (D.col i ρ) = ∑ q, pr (D.p ρ) fun ω => ∃ x, (D.f ρ q).slot ω = some x ∧ D.W i x := mean_sum _ _ _

/-- Rows placed for the draw `y`: outcomes without bad lengths, all slots allowed and available, all slots different inside a row and between rows; at most `e` rows of each class are missing;
every window receives at least the expected number of requests up to `e`. -/
def Done (y : I → A) (e : ℝ) : Prop :=
  ∃ (M : Finset D.R) (g : D.R → D.J → Fin H), (∀ ρ ∈ M, (∀ q, ¬ (D.f ρ q).bad (g ρ)) ∧ (∀ q x, (D.f ρ q).slot (g ρ) = some x → x ∈ D.X₀ ∧ D.av x y) ∧
      ∀ q q' x, q ≠ q' → (D.f ρ q).slot (g ρ) = some x → (D.f ρ q').slot (g ρ) ≠ some x) ∧
    (∀ ρ ∈ M, ∀ ρ' ∈ M, ρ ≠ ρ' → ∀ q q' x, (D.f ρ q).slot (g ρ) = some x → (D.f ρ' q').slot (g ρ') ≠ some x) ∧ (∀ j, ((univ.filter fun ρ => D.cls ρ = j ∧ ρ ∉ M).card : ℝ) ≤ e) ∧
    ∀ i, ∑ ρ, ∑ q, pr (D.p ρ) (fun ω => ∃ x, (D.f ρ q).slot ω = some x ∧ D.W i x) - e ≤ ∑ ρ ∈ M, ∑ q, ch (∃ x, (D.f ρ q).slot (g ρ) = some x ∧ D.W i x)

theorem done_of (hb : 0 < b) (hc : 1 ≤ c) (hr : 1 ≤ r) {z : ℝ} (ht : D.Tame z) {y : I → A} {e : ℝ} (h : (D.sys hb hc hr ht).PlacedF y D.col e) : D.Done y e := by
  obtain ⟨M, g, h1, h2, h3, h4⟩ := h
  have key {ρ : D.R} (hρ : ρ ∈ M) {q x} (h : (D.f ρ q).slot (g ρ) = some x) : x ∈ D.X₀ := Classical.byContradiction fun hx => (h1 ρ hρ).1.1 ⟨q, .inr ⟨x, hx, h⟩⟩
  refine ⟨M, g, fun ρ hρ => ⟨fun q hq => (h1 ρ hρ).1.1 ⟨q, .inl hq⟩, fun q x h => ⟨key hρ h, (h1 ρ hρ).2 q ⟨x, key hρ h⟩ (D.sl_some.2 h)⟩, fun q q' x hq h h' => ?_⟩, fun ρ hρ ρ' hρ' hne q q' x h h' => ?_, h3, fun i => ?_⟩
  · exact hq ((h1 ρ hρ).1.2 q q' ⟨x, key hρ h⟩ (D.sl_some.2 h) (D.sl_some.2 h'))
  · exact h2 ρ hρ ρ' hρ' hne q q' ⟨x, key hρ h⟩ (D.sl_some.2 h) (D.sl_some.2 h')
  · simp only [← D.mean_col]; exact h4 i

end Fam

/-- **Placing families of spread rows on all scales.** -/
theorem place_fams (n r : ℕ) {c p₀ ε η : ℝ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hε : 0 < ε) (hη : 0 < η) : ∃ z : ℝ, 0 < z ∧ ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ U ≥ U₀, ∀ (m : ℕ) {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (H : ℕ) (D : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)), (∀ j, (D j).Tame z) → prob (product P) (fun y => ∃ j < m, ¬ (D j).Done y (ε*(2^j*U : ℕ))) ≤ η := by
  obtain ⟨z, z0, U₀, h⟩ := place_scalesF n r (C := 5*r^3*c^3) (by positivity) hp hp1 hε hη
  refine ⟨z, z0, max U₀ 1, le_max_right _ _, fun U hU m I A _ _ _ P H D ht => ?_⟩
  have hb (j : ℕ) : (0:ℝ) < (2^j*U : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos j) ((le_max_right _ _).trans hU))
  refine le_trans (mono (product P) fun y => ?_) (h U ((le_max_left _ _).trans hU) m P (fun j => (D j).sys (hb j) hc hr (ht j)) (fun j => (D j).col) (fun j => (D j).col_nn) fun j => (D j).col_le)
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨j, hj, h3⟩ := h1
    exact absurd ⟨j, hj, fun h4 => h3 ((D j).done_of (hb j) hc hr (ht j) h4)⟩ h2
  · exact zero_le_one
  · exact le_rfl
end
end LargeTrees.LongChains
