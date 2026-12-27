import LargeTrees.LongChains.Placement.NearlyAllRows
import LargeTrees.Round.Availability

/-!
# Classes 3/4: placing nearly all rows on all scales together

`Sys b`: a family of rows of size `b` (`O(b)` rows and slots; a slot has probability `O(1/b)` in a row, two slots `O(1/b^2)`; no slot is overloaded; slots are available through
independent trials). For families of sizes `U, 2U, 4U, …` on the same trials see `place_scalesF` in `LongChains/Placement/Windows.lean`.
The bulk of the packets is the last scale, fork bundles near the ends are the earlier ones. One application of `early`.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding
open scoped Classical

section single
variable {R Req X T Ω : Type} [Fintype R] [Fintype Req] [Fintype X] [Fintype Ω] {ℓ : Law Ω} {sl : Req → Ω → Option X} {C b : ℝ} {r : ℕ} {tie : Req → Req → Prop}

/-- Slots used by an outcome of a row. -/
noncomputable def sls (sl : Req → Ω → Option X) (ω : Ω) : Finset X := univ.biUnion fun q => (sl q ω).toFinset
omit [Fintype X] [Fintype Ω] in
theorem mem_sls {ω : Ω} {x : X} : x ∈ sls sl ω ↔ ∃ q, sl q ω = some x := by
  simp only [sls, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
omit [Fintype X] [Fintype Ω] in
theorem sls_card (ω : Ω) : (sls sl ω).card ≤ Fintype.card Req :=
  (card_biUnion_le_card_mul _ _ 1 fun q _ => by cases sl q ω <;> simp).trans (by rw [mul_one, card_univ])

theorem pr_or {Ω : Type} [Fintype Ω] {p : Law Ω} (Q Q' : Ω → Prop) : pr p (fun ω => Q ω ∨ Q' ω) ≤ pr p Q + pr p Q' := by
  unfold pr
  rw [← add]
  refine mono _ fun ω => ?_
  by_cases h : Q ω
  · rw [ch_of h]; exact (ch_le _).trans (le_add_of_nonneg_right (ch_nn _))
  · by_cases h' : Q' ω
    · rw [ch_of h']; exact (ch_le _).trans (le_add_of_nonneg_left (ch_nn _))
    · rw [ch_not (not_or.2 ⟨h, h'⟩)]; exact _root_.add_nonneg (ch_nn _) (ch_nn _)

theorem pairs_card (cQ : Fintype.card Req ≤ r) : ((((univ : Finset (Req × Req)).filter fun p => p.1 ≠ p.2 ∧ ¬ tie p.1 p.2).card : ℕ) : ℝ) ≤ r*r := by
  refine (show ((((univ : Finset (Req × Req)).filter fun p => p.1 ≠ p.2 ∧ ¬ tie p.1 p.2).card : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) from Nat.cast_le.2 ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_prod]; exact Nat.mul_le_mul cQ cQ))).trans ?_
  rw [Nat.cast_mul]

omit [Fintype X] in
theorem sls_one (hC : 0 ≤ C/b) (cQ : Fintype.card Req ≤ r) (h1 : ∀ q x, pr ℓ (fun ω => sl q ω = some x) ≤ C/b) (x : X) : pr ℓ (fun ω => x ∈ sls sl ω) ≤ r*(C/b) := by
  refine ((pr_mono fun ω h => by obtain ⟨q, hq⟩ := mem_sls.1 h; exact ⟨q, mem_univ q, hq⟩).trans (pr_ex univ fun q ω => sl q ω = some x)).trans ((sum_le_sum fun q _ => h1 q x).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cQ) hC

omit [Fintype X] in
theorem sls_two (hC : 0 ≤ C) (cQ : Fintype.card Req ≤ r) (h2 : ∀ q q' x y, q ≠ q' → ¬ tie q q' → pr ℓ (fun ω => sl q ω = some x ∧ sl q' ω = some y) ≤ C/b^2) {x y : X} :
    pr ℓ (fun ω => ∃ q q', q ≠ q' ∧ ¬ tie q q' ∧ sl q ω = some x ∧ sl q' ω = some y) ≤ r*r*(C/b^2) := by
  refine (pr_mono (Q' := fun ω => ∃ p ∈ (univ : Finset (Req × Req)).filter (fun p => p.1 ≠ p.2 ∧ ¬ tie p.1 p.2), sl p.1 ω = some x ∧ sl p.2 ω = some y) fun ω h => ?_).trans ((pr_ex _ fun (p : Req × Req) ω => sl p.1 ω = some x ∧ sl p.2 ω = some y).trans ?_)
  · obtain ⟨q, q', h3, h4, h5⟩ := h
    exact ⟨(q, q'), mem_filter.2 ⟨mem_univ _, h3, h4⟩, h5⟩
  · refine (sum_le_sum fun p hp => h2 p.1 p.2 x y (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (pairs_card cQ) (by positivity)

omit [Fintype X] [Fintype Ω] in
/-- Two different slots of a row belong to a tied pair or to an ordinary pair of requests. -/
theorem sls_pair {ω : Ω} {x y : X} (hxy : x ≠ y) (hx : x ∈ sls sl ω) (hy : y ∈ sls sl ω) :
    (∃ q q', q ≠ q' ∧ ¬ tie q q' ∧ sl q ω = some x ∧ sl q' ω = some y) ∨ ∃ q q', tie q q' ∧ sl q ω = some x ∧ sl q' ω = some y := by
  obtain ⟨q, hq⟩ := mem_sls.1 hx; obtain ⟨q', hq'⟩ := mem_sls.1 hy
  by_cases h : tie q q'
  · exact .inr ⟨q, q', h, hq, hq'⟩
  · exact .inl ⟨q, q', fun e : q = q' => hxy (by subst e; exact Option.some.inj (hq.symm.trans hq')), h, hq, hq'⟩

theorem sls_inval (hb : 0 < b) (hC : 0 ≤ C) (cX : (Fintype.card X : ℝ) ≤ r*b) (cQ : Fintype.card Req ≤ r) (tv : ∀ q q' ω x, tie q q' → sl q ω = some x → sl q' ω ≠ some x) (h2 : ∀ q q' x y, q ≠ q' → ¬ tie q q' → pr ℓ (fun ω => sl q ω = some x ∧ sl q' ω = some y) ≤ C/b^2) :
    pr ℓ (fun ω => ¬ ∀ q q' x, sl q ω = some x → sl q' ω = some x → q = q') ≤ r^3*C/b := by
  refine (pr_mono (Q' := fun ω => ∃ p ∈ ((univ : Finset (Req × Req)).filter (fun p => p.1 ≠ p.2 ∧ ¬ tie p.1 p.2)) ×ˢ (univ : Finset X), sl p.1.1 ω = some p.2 ∧ sl p.1.2 ω = some p.2) fun ω h => ?_).trans
    ((pr_ex _ fun (p : (Req × Req) × X) ω => sl p.1.1 ω = some p.2 ∧ sl p.1.2 ω = some p.2).trans ?_)
  · push_neg at h
    obtain ⟨q, q', x, hq, hq', hne⟩ := h
    exact ⟨((q, q'), x), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hne, fun ht => tv q q' ω x ht hq hq'⟩, mem_univ _⟩, hq, hq'⟩
  · refine (sum_le_sum fun p hp => h2 p.1.1 p.1.2 p.2 p.2 (mem_filter.1 (mem_product.1 hp).1).2.1 (mem_filter.1 (mem_product.1 hp).1).2.2).trans ?_
    rw [sum_const, nsmul_eq_mul, card_product, card_univ, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (pairs_card cQ) cX (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
    field_simp; ring

/-- Two slots of a row use the same trial. -/
theorem sls_coll (hb : 0 < b) (hC : 0 ≤ C) (cX : (Fintype.card X : ℝ) ≤ r*b) (cQ : Fintype.card Req ≤ r) (h2 : ∀ q q' x y, q ≠ q' → ¬ tie q q' → pr ℓ (fun ω => sl q ω = some x ∧ sl q' ω = some y) ≤ C/b^2)
    (tx : X → Finset T) (htx : ∀ x, (tx x).card ≤ r) (hxt : ∀ t, (univ.filter fun x => t ∈ tx x).card ≤ r) (tc : pr ℓ (fun ω => ∃ q q', tie q q' ∧ ∃ x y, sl q ω = some x ∧ sl q' ω = some y ∧ ¬ Disjoint (tx x) (tx y)) ≤ C/b) :
    pr ℓ (fun ω => ∃ x ∈ sls sl ω, ∃ y ∈ sls sl ω, x ≠ y ∧ ¬ Disjoint (tx x) (tx y)) ≤ r^5*C/b + C/b := by
  obtain ⟨N, hN⟩ : ∃ N : X → Finset X, N = fun x => (tx x).biUnion fun t => univ.filter fun y => t ∈ tx y := ⟨_, rfl⟩
  have cN (x) : (N x).card ≤ r*r := by
    rw [hN]; exact (card_biUnion_le_card_mul _ _ r fun t _ => hxt t).trans (Nat.mul_le_mul_right _ (htx x))
  refine (pr_mono (Q' := fun ω => (∃ p ∈ ((univ : Finset X).sigma N).filter (fun p => p.1 ≠ p.2), ∃ q q', q ≠ q' ∧ ¬ tie q q' ∧ sl q ω = some p.1 ∧ sl q' ω = some p.2) ∨
      ∃ q q', tie q q' ∧ ∃ x y, sl q ω = some x ∧ sl q' ω = some y ∧ ¬ Disjoint (tx x) (tx y)) fun ω h => ?_).trans ((pr_or _ _).trans (_root_.add_le_add ?_ tc))
  · obtain ⟨x, hx, y, hy, hxy, hd⟩ := h
    obtain ⟨t, h3, h4⟩ := not_disjoint_iff.1 hd
    rcases sls_pair (tie := tie) hxy hx hy with h5 | ⟨q, q', h5, h6, h7⟩
    · exact .inl ⟨⟨x, y⟩, mem_filter.2 ⟨mem_sigma.2 ⟨mem_univ _, by rw [hN]; exact mem_biUnion.2 ⟨t, h3, mem_filter.2 ⟨mem_univ _, h4⟩⟩⟩, hxy⟩, h5⟩
    · exact .inr ⟨q, q', h5, x, y, h6, h7, hd⟩
  · refine (pr_ex _ fun (p : (_ : X) × X) ω => ∃ q q', q ≠ q' ∧ ¬ tie q q' ∧ sl q ω = some p.1 ∧ sl q' ω = some p.2).trans ((sum_le_sum fun p _ => sls_two hC cQ h2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h3 : ((((univ : Finset X).sigma N).filter fun p => p.1 ≠ p.2).card : ℝ) ≤ r*b*(r*r) := by
      have h4 : (((univ : Finset X).sigma N).filter fun p => p.1 ≠ p.2).card ≤ Fintype.card X * (r*r) :=
        (card_filter_le _ _).trans ((card_sigma _ _).trans_le ((sum_le_card_nsmul _ _ _ fun x _ => cN x).trans_eq (by rw [smul_eq_mul, card_univ])))
      refine (Nat.cast_le.2 h4).trans ?_
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right cX (by positivity)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    field_simp; ring
end single

/-- A family of rows of size `b` on the trials `P`. Two requests with `tie` (a label and its distance to a fixed label) may determine each other; every pair of slots then has total weight at most `z` in such requests. -/
structure Sys {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (n r : ℕ) (C p₀ z b : ℝ) where
  R : Type
  Req : Type
  X : Type
  Ω : Type
  fR : Fintype R
  fQ : Fintype Req
  fX : Fintype X
  fΩ : Fintype Ω
  ℓ : R → Law Ω
  sl : R → Req → Ω → Option X
  bd : R → Ω → Prop
  cls : R → Fin n
  av : X → (I → A) → Prop
  tx : X → Finset I
  px : X → ℝ
  cR : (Fintype.card R : ℝ) ≤ r*b
  cX : (Fintype.card X : ℝ) ≤ r*b
  cQ : Fintype.card Req ≤ r
  p0 : ∀ x, p₀ ≤ px x
  p1 : ∀ x, px x ≤ 1
  dep : ∀ x, Depends (tx x) fun ω => ch (av x ω)
  mn : ∀ x, mean (product P) (fun ω => ch (av x ω)) = px x
  txc : ∀ x, (tx x).card ≤ r
  few : ∀ t, (univ.filter fun x => t ∈ tx x).card ≤ r
  bad : ∀ ρ, pr (ℓ ρ) (bd ρ) ≤ C/b
  one : ∀ ρ q x, pr (ℓ ρ) (fun ω => sl ρ q ω = some x) ≤ C/b
  tie : R → Req → Req → Prop
  two : ∀ ρ q q' x y, q ≠ q' → ¬ tie ρ q q' → pr (ℓ ρ) (fun ω => sl ρ q ω = some x ∧ sl ρ q' ω = some y) ≤ C/b^2
  tv : ∀ ρ q q' ω x, tie ρ q q' → sl ρ q ω = some x → sl ρ q' ω ≠ some x
  tc : ∀ ρ, pr (ℓ ρ) (fun ω => ∃ q q', tie ρ q q' ∧ ∃ x y, sl ρ q ω = some x ∧ sl ρ q' ω = some y ∧ ¬ Disjoint (tx x) (tx y)) ≤ C/b
  tl : ∀ x y, ∑ ρ, pr (ℓ ρ) (fun ω => ∃ q q', tie ρ q q' ∧ sl ρ q ω = some x ∧ sl ρ q' ω = some y) ≤ z
  cap : ∀ x, ∑ ρ, ∑ q, pr (ℓ ρ) (fun ω => sl ρ q ω = some x) ≤ px x

attribute [instance] Sys.fR Sys.fQ Sys.fX Sys.fΩ

section sys
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {n r : ℕ} {C p₀ z b : ℝ} (D : Sys P n r C p₀ z b)
namespace Sys

/-- Outcomes that may be used: valid, and no two slots on the same trial. -/
def Use (ρ : D.R) (ω : D.Ω) : Prop := Valid D.sl D.bd ρ ω ∧ ¬ ∃ x ∈ sls (D.sl ρ) ω, ∃ y ∈ sls (D.sl ρ) ω, x ≠ y ∧ ¬ Disjoint (D.tx x) (D.tx y)
/-- Pairs of a row and a usable outcome. -/
abbrev Ed := {a : D.R × D.Ω // D.Use a.1 a.2}
/-- Tokens of a pair: the row and its slots. -/
noncomputable def tok (e : D.Ed) : Finset (D.R ⊕ D.X) := insert (.inl e.1.1) ((sls (D.sl e.1.1) e.1.2).image .inr)
/-- Weight of a pair. -/
def wt (e : D.Ed) : ℝ := (D.ℓ e.1.1).mass e.1.2
/-- Trials of a token. -/
def tr : D.R ⊕ D.X → Finset I := Sum.elim (fun _ => ∅) D.tx
/-- Normalized availability of a token. -/
noncomputable def avl : D.R ⊕ D.X → (I → A) → ℝ := Sum.elim (fun _ _ => 1) fun x y => ch (D.av x y) / D.px x

theorem row_tok {e : D.Ed} {ρ : D.R} : Sum.inl ρ ∈ D.tok e ↔ e.1.1 = ρ := by simp [tok, eq_comm]
theorem slot_tok {e : D.Ed} {x : D.X} : Sum.inr x ∈ D.tok e ↔ x ∈ sls (D.sl e.1.1) e.1.2 := by simp [tok]

/-- Sums over usable pairs. -/
theorem sum_ed (F : D.R → D.Ω → Prop) : ∑ e : D.Ed, D.wt e * ch (F e.1.1 e.1.2) = ∑ ρ, pr (D.ℓ ρ) fun ω => D.Use ρ ω ∧ F ρ ω := by
  unfold wt pr mean
  rw [← sum_product', univ_product_univ]
  rw [show (∑ e : D.Ed, (D.ℓ e.1.1).mass e.1.2 * ch (F e.1.1 e.1.2)) = ∑ a ∈ univ.filter (fun a : D.R × D.Ω => D.Use a.1 a.2), (D.ℓ a.1).mass a.2 * ch (F a.1 a.2) from
    (sum_subtype _ (fun a => by simp) fun a : D.R × D.Ω => (D.ℓ a.1).mass a.2 * ch (F a.1 a.2)).symm, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : D.Use a.1 a.2
  · rw [if_pos h]; congr 2; exact propext ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
  · rw [if_neg h]; show 0 = (D.ℓ a.1).mass a.2 * ch (D.Use a.1 a.2 ∧ F a.1 a.2); rw [ch_not fun h1 => h h1.1, mul_zero]

theorem load_row (ρ : D.R) : load D.tok D.wt (.inl ρ) ≤ 1 := by
  have h : load D.tok D.wt (.inl ρ) = ∑ e : D.Ed, D.wt e * ch (e.1.1 = ρ) := sum_congr rfl fun e _ => by
    unfold inc; by_cases h : e.1.1 = ρ
    · rw [if_pos (D.row_tok.2 h), ch_of h]
    · rw [if_neg fun h1 => h (D.row_tok.1 h1), ch_not h]
  rw [h, D.sum_ed fun ρ' _ => ρ' = ρ]
  refine (sum_eq_single ρ (fun ρ' _ h1 => ?_) fun h1 => absurd (mem_univ _) h1).trans_le ?_
  · unfold pr; rw [show (fun ω => ch (D.Use ρ' ω ∧ ρ' = ρ)) = fun _ => 0 from funext fun ω => ch_not fun h2 => h1 h2.2]; exact constant _ _
  · exact (mono _ fun ω => ch_le _).trans_eq (constant _ 1)

theorem load_slot (x : D.X) : load D.tok D.wt (.inr x) ≤ D.px x := by
  have h : load D.tok D.wt (.inr x) = ∑ e : D.Ed, D.wt e * ch (x ∈ sls (D.sl e.1.1) e.1.2) := sum_congr rfl fun e _ => by
    unfold inc; by_cases h : x ∈ sls (D.sl e.1.1) e.1.2
    · rw [if_pos (D.slot_tok.2 h), ch_of h]
    · rw [if_neg fun h1 => h (D.slot_tok.1 h1), ch_not h]
  rw [h, D.sum_ed fun ρ ω => x ∈ sls (D.sl ρ) ω]
  refine (sum_le_sum fun ρ _ => ?_).trans (D.cap x)
  exact (pr_mono fun ω h => by obtain ⟨q, hq⟩ := mem_sls.1 h.2; exact ⟨q, mem_univ q, hq⟩).trans (pr_ex univ fun q ω => D.sl ρ q ω = some x)

/-- Two tokens are rarely used together. -/
theorem link_le (hb : 1 ≤ b) (hC : 0 ≤ C) (hz : 0 ≤ z) {u v : D.R ⊕ D.X} (huv : u ≠ v) : link D.tok D.wt u v ≤ (r^3*C + r*C)/b + z := by
  have b0 : 0 < b := by linarith
  have key (F : D.R → D.Ω → Prop) (hF : ∀ e : D.Ed, u ∈ D.tok e → v ∈ D.tok e → F e.1.1 e.1.2) : link D.tok D.wt u v ≤ ∑ ρ, pr (D.ℓ ρ) (F ρ) := by
    refine le_trans (sum_le_sum fun e _ => ?_) ((D.sum_ed F).le.trans (sum_le_sum fun ρ _ => pr_mono fun ω h => h.2))
    have hw : 0 ≤ D.wt e := (D.ℓ _).pos _
    show D.wt e * (if u ∈ D.tok e then 1 else 0) * (if v ∈ D.tok e then 1 else 0) ≤ _
    split_ifs with h1 h2
    · rw [mul_one, mul_one, ch_of (hF e h1 h2), mul_one]
    all_goals simp only [mul_zero, zero_mul]; exact mul_nonneg hw (ch_nn _)
  have one (ρ : D.R) (x : D.X) : ∑ ρ', pr (D.ℓ ρ') (fun ω => ρ' = ρ ∧ x ∈ sls (D.sl ρ') ω) ≤ (r^3*C + r*C)/b := by
    refine (sum_eq_single ρ (fun ρ' _ h1 => ?_) fun h1 => absurd (mem_univ _) h1).trans_le ?_
    · unfold pr; rw [show (fun ω => ch (ρ' = ρ ∧ x ∈ sls (D.sl ρ') ω)) = fun _ => 0 from funext fun ω => ch_not fun h2 => h1 h2.1]; exact constant _ _
    · refine (pr_mono fun ω h => h.2).trans ((sls_one (by positivity) D.cQ (D.one ρ) x).trans ?_)
      rw [← mul_div_assoc]; gcongr; have : 0 ≤ (r:ℝ)^3*C := by positivity
      linarith
  rcases u with ρ | x <;> rcases v with ρ' | y
  · refine (key (fun _ _ => False) fun e h1 h2 => huv (by rw [← D.row_tok.1 h1, ← D.row_tok.1 h2])).trans (le_add_of_le_of_nonneg ?_ hz)
    rw [sum_congr rfl fun ρ _ => show pr (D.ℓ ρ) (fun _ => False) = 0 by unfold pr; rw [show (fun _ : D.Ω => ch False) = fun _ => 0 from funext fun ω => ch_not not_false]; exact constant _ _, sum_const_zero]
    positivity
  · exact (key _ fun e h1 h2 => ⟨D.row_tok.1 h1, D.slot_tok.1 h2⟩).trans (le_add_of_le_of_nonneg (one ρ y) hz)
  · exact (key _ fun e h1 h2 => ⟨D.row_tok.1 h2, D.slot_tok.1 h1⟩).trans (le_add_of_le_of_nonneg (one ρ' x) hz)
  · refine (key (fun ρ ω => (∃ q q', q ≠ q' ∧ ¬ D.tie ρ q q' ∧ D.sl ρ q ω = some x ∧ D.sl ρ q' ω = some y) ∨ ∃ q q', D.tie ρ q q' ∧ D.sl ρ q ω = some x ∧ D.sl ρ q' ω = some y) fun e h1 h2 => sls_pair (tie := D.tie e.1.1) (fun h => huv (congrArg _ h)) (D.slot_tok.1 h1) (D.slot_tok.1 h2)).trans ((sum_le_sum fun ρ _ => pr_or _ _).trans ?_)
    rw [sum_add_distrib]
    refine _root_.add_le_add ((sum_le_sum fun ρ _ => sls_two hC D.cQ (D.two ρ)).trans ?_) (D.tl x y)
    rw [sum_const, nsmul_eq_mul, card_univ]
    refine (mul_le_mul_of_nonneg_right D.cR (by positivity)).trans ?_
    rw [show r*b*(r*r*(C/b^2)) = r^3*C/b by field_simp; ring]
    gcongr; have : 0 ≤ (r:ℝ)*C := by positivity
    linarith

theorem avail (hp : 0 < p₀) (hp1 : p₀ ≤ 1) : Round.Avail D.tok D.wt P D.tr D.avl (r+1) (1/p₀) (r+1) where
  dep := fun v => by
    rcases v with ρ | x
    · exact fun _ _ _ => rfl
    · exact fun y y' h => by show ch _ / _ = ch _ / _; rw [show ch (D.av x y) = ch (D.av x y') from D.dep x y y' h]
  nn := fun v y => by rcases v with ρ | x; exacts [zero_le_one, div_nonneg (ch_nn _) (hp.le.trans (D.p0 x))]
  le := fun v y => by
    rcases v with ρ | x
    · exact (one_le_div hp).2 hp1
    · exact div_le_div₀ zero_le_one (ch_le _) hp (D.p0 x)
  mean_one := fun v => by
    rcases v with ρ | x
    · exact constant _ _
    · have h1 : 0 < D.px x := hp.trans_le (D.p0 x)
      show mean _ (fun y => ch (D.av x y) / D.px x) = 1
      rw [show (fun y => ch (D.av x y) / D.px x) = fun y => (D.px x)⁻¹ * ch (D.av x y) from funext fun y => by rw [div_eq_inv_mul], mul, D.mn, inv_mul_cancel₀ h1.ne']
  small := fun v => by
    rcases v with ρ | x
    · show (((∅ : Finset I).card : ℕ) : ℝ) ≤ _; rw [card_empty, Nat.cast_zero]; positivity
    · have : (((D.tx x).card : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (D.txc x)
      show (((D.tx x).card : ℕ) : ℝ) ≤ _; linarith
  few := fun i => by
    have h1 : (univ.filter fun v => i ∈ D.tr v) = (univ.filter fun x => i ∈ D.tx x).image Sum.inr := by
      ext v; rcases v with ρ | x <;> simp [tr]
    have h2 : (univ.filter fun v => i ∈ D.tr v).card ≤ r := by rw [h1]; exact card_image_le.trans (D.few i)
    have : ((univ.filter fun v => i ∈ D.tr v).card : ℝ) ≤ r := Nat.cast_le.2 h2
    convert this.trans (by linarith : (r:ℝ) ≤ r + 1)
  disj := fun e u hu v hv huv => by
    rcases u with ρ | x
    · exact disjoint_empty_left _
    rcases v with ρ | y
    · exact disjoint_empty_right _
    exact Classical.byContradiction fun h => e.2.2 ⟨x, D.slot_tok.1 hu, y, D.slot_tok.1 hv, fun h1 => huv (congrArg _ h1), h⟩
  nonempty := fun e => insert_nonempty _ _
  rank := fun e => (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ((sls_card _).trans D.cQ)))
  wnn := fun e => (D.ℓ _).pos _
  cap := fun v y => by
    rcases v with ρ | x
    · exact (one_mul _).trans_le (D.load_row ρ)
    · have h1 : 0 < D.px x := hp.trans_le (D.p0 x)
      show ch (D.av x y) / D.px x * _ ≤ 1
      rw [div_mul_eq_mul_div, div_le_one h1]
      exact (mul_le_of_le_one_left (load_nn _ (fun e : D.Ed => (D.ℓ _).pos _) _) (ch_le _)).trans (D.load_slot x)

theorem unuse (hb : 0 < b) (hC : 0 ≤ C) (ρ : D.R) : pr (D.ℓ ρ) (fun ω => ¬ D.Use ρ ω) ≤ (2*C + r^3*C + r^5*C)/b := by
  refine (pr_mono (Q' := fun ω => (D.bd ρ ω ∨ ¬ ∀ q q' x, D.sl ρ q ω = some x → D.sl ρ q' ω = some x → q = q') ∨
    ∃ x ∈ sls (D.sl ρ) ω, ∃ y ∈ sls (D.sl ρ) ω, x ≠ y ∧ ¬ Disjoint (D.tx x) (D.tx y)) fun ω h => ?_).trans ((pr_or _ _).trans ?_)
  · by_cases h1 : ∃ x ∈ sls (D.sl ρ) ω, ∃ y ∈ sls (D.sl ρ) ω, x ≠ y ∧ ¬ Disjoint (D.tx x) (D.tx y)
    · exact .inr h1
    by_cases h2 : D.bd ρ ω
    · exact .inl (.inl h2)
    exact .inl (.inr fun h3 => h ⟨⟨h2, h3⟩, h1⟩)
  · have h1 := (pr_or _ _).trans (_root_.add_le_add (D.bad ρ) (sls_inval hb hC D.cX D.cQ (D.tv ρ) (D.two ρ)))
    refine (_root_.add_le_add h1 (sls_coll hb hC D.cX D.cQ (D.two ρ) D.tx D.txc (fun t => by convert D.few t) (D.tc ρ))).trans_eq ?_
    rw [add_div, add_div, mul_div_assoc 2 C b]; ring

/-- Expected number of placed rows of a class. -/
theorem target (hb : 0 < b) (hC : 0 ≤ C) (i : Fin n) : ((univ.filter fun ρ => D.cls ρ = i).card : ℝ) - r*(2*C + r^3*C + r^5*C) ≤ ∑ e : D.Ed, D.wt e * ch (D.cls e.1.1 = i) := by
  rw [D.sum_ed fun ρ _ => D.cls ρ = i]
  have k4 : ∑ ρ ∈ univ.filter (fun ρ => D.cls ρ = i), (1 - (2*C + r^3*C + r^5*C)/b) ≤ ∑ ρ, pr (D.ℓ ρ) (fun ω => D.Use ρ ω ∧ D.cls ρ = i) := by
    refine (sum_le_sum fun ρ hρ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ρ _ _ => pr_nn _)
    have k5 := D.unuse hb hC ρ
    have k6 : pr (D.ℓ ρ) (D.Use ρ) ≤ pr (D.ℓ ρ) fun ω => D.Use ρ ω ∧ D.cls ρ = i := pr_mono fun ω h => ⟨h, (mem_filter.1 hρ).2⟩
    rw [pr_not] at k5; linarith
  refine le_trans ?_ k4
  rw [sum_const, nsmul_eq_mul, mul_sub, mul_one]
  refine sub_le_sub_left ?_ _
  have k7 : ((univ.filter fun ρ => D.cls ρ = i).card : ℝ) ≤ r*b := (Nat.cast_le.2 (card_filter_le _ _)).trans (by rw [card_univ]; exact D.cR)
  refine (mul_le_mul_of_nonneg_right k7 (by positivity)).trans_eq ?_
  field_simp; ring

end Sys
end sys

end LargeTrees.LongChains
