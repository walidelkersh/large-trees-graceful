import LargeTrees.LongChains.Colouring.RowFamilies

/-!
# Class 4: rows with bundled slots

A variable next to a big hub `a` takes the slot `(a, y)` instead of its label `y`: the slot stands for the gadget with the centre `y` and for the distance to the hub. `HBun`: what the bundles of a family need.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r K : ℕ} {c p₀ b : ℝ}

/-- Bundles of a family: the variable `v s` of the row `ρ` belongs to the big hub `hb ρ s`. -/
structure HBun (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H))
    (avB : Fin K × Fin H → (I → A) → Prop) (txB : Fin K × Fin H → Finset I) (pxB : Fin K × Fin H → ℝ) : Prop where
  inj : Function.Injective v
  cX : (D.X₀.card : ℝ) + Y₀.card ≤ r*b
  cQ : Fintype.card D.Req + Fintype.card S ≤ r
  p0 : ∀ p ∈ Y₀, p₀ ≤ pxB p
  p1 : ∀ p ∈ Y₀, pxB p ≤ 1
  dep : ∀ p ∈ Y₀, Depends (txB p) fun ω => ch (avB p ω)
  mn : ∀ p ∈ Y₀, mean (product P) (fun ω => ch (avB p ω)) = pxB p
  txc : ∀ p ∈ Y₀, (txB p).card ≤ r
  few : ∀ t, (D.X₀.filter fun x => t ∈ D.tx x).card + (Y₀.filter fun p => t ∈ txB p).card ≤ r
  lab : ∀ ρ s a, hb ρ s = some a → ∀ q k, D.f ρ q ≠ .lab k (v s)
  fix : ∀ ρ s a, hb ρ s = some a → ∀ q σ e, D.f ρ q ≠ .fix (v s) σ e
  sup : ∀ ρ s a, hb ρ s = some a → pr (D.p ρ) (fun ω => (a, ω (v s)) ∉ Y₀) ≤ c/b
  cap : ∀ p ∈ Y₀, ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => hb ρ s = some p.1 ∧ ω (v s) = p.2) ≤ pxB p

section
variable {D : Fam P H n r c p₀ b} {S : Type} [Fintype S] {v : S → D.J} {hb : D.R → S → Option (Fin K)} {Y₀ : Finset (Fin K × Fin H)}
  {avB : Fin K × Fin H → (I → A) → Prop} {txB : Fin K × Fin H → Finset I} {pxB : Fin K × Fin H → ℝ}

/-- Requests of a row, a bundle counted as the centre. -/
def fB (D : Fam P H n r c p₀ b) (v : S → D.J) (hb : D.R → S → Option (Fin K)) (ρ : D.R) : D.Req ⊕ S → Rq D.J := Sum.elim (D.f ρ) fun s => (hb ρ s).elim .no fun _ => .lab 1 (v s)

omit [Fintype S] in
theorem fB_lab {ρ : D.R} {s : S} {k i} (h : fB D v hb ρ (.inr s) = .lab k i) : ∃ a, hb ρ s = some a ∧ v s = i := by
  unfold fB at h; dsimp only [Sum.elim_inr] at h
  rcases h1 : hb ρ s with _ | a
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h; exact ⟨a, rfl, rfl⟩

omit [Fintype S] in
theorem fB_or (ρ : D.R) (s : S) : fB D v hb ρ (.inr s) = .no ∨ ∃ a, hb ρ s = some a ∧ fB D v hb ρ (.inr s) = .lab 1 (v s) := by
  unfold fB; dsimp only [Sum.elim_inr]
  rcases h1 : hb ρ s with _ | a
  · exact .inl rfl
  · exact .inr ⟨a, rfl, rfl⟩

theorem fB_ind (B : HBun D v hb Y₀ avB txB pxB) (ρ : D.R) : Rq.Indep (fB D v hb ρ) := by
  have g := D.ind ρ
  have nl : ∀ {s q k i}, fB D v hb ρ (.inr s) = .lab k i → D.f ρ q ≠ .lab k i := fun {s q k i} h => by
    obtain ⟨a, h1, rfl⟩ := fB_lab h; exact B.lab ρ s a h1 q k
  have nl' : ∀ {s q k k' i}, fB D v hb ρ (.inr s) = .lab k i → D.f ρ q = .lab k' i → False := fun {s q k k' i} h h' => by
    obtain ⟨a, h1, rfl⟩ := fB_lab h; exact B.lab ρ s a h1 q k' h'
  have ne : ∀ {s i j σ τ}, fB D v hb ρ (.inr s) ≠ .len i j σ τ := fun {s i j σ τ} h => by
    rcases fB_or (v := v) (hb := hb) ρ s with h1 | ⟨a, -, h1⟩ <;> rw [h1] at h <;> cases h
  have nf : ∀ {s i σ e}, fB D v hb ρ (.inr s) ≠ .fix i σ e := fun {s i σ e} h => by
    rcases fB_or (v := v) (hb := hb) ρ s with h1 | ⟨a, -, h1⟩ <;> rw [h1] at h <;> cases h
  refine ⟨fun q q' k k' i h1 h2 => ?_, fun q i j σ τ h1 => ?_, fun q q' i j σ τ i' j' σ' τ' hq h1 h2 => ?_, fun q q' i σ e σ' e' h1 h2 => ?_⟩
  · rcases q with q | s <;> rcases q' with q' | s'
    · exact congrArg _ (g.lab q q' k k' i h1 h2)
    · exact (nl' h2 h1).elim
    · exact (nl' h1 h2).elim
    · obtain ⟨a, -, h3⟩ := fB_lab h1; obtain ⟨a', -, h4⟩ := fB_lab h2
      exact congrArg _ (B.inj (h3.trans h4.symm))
  · rcases q with q | s
    · exact g.ne q i j σ τ h1
    · exact (ne h1).elim
  · rcases q with q | s
    · rcases q' with q' | s'
      · exact g.len q q' i j σ τ i' j' σ' τ' (fun h => hq (congrArg _ h)) h1 h2
      · exact (ne h2).elim
    · exact (ne h1).elim
  · rcases q with q | s
    · rcases q' with q' | s'
      · exact congrArg _ (g.fix q q' i σ e σ' e' h1 h2)
      · exact (nf h2).elim
    · exact (nf h1).elim

/-- Slots and bundles. -/
abbrev XB (D : Fam P H n r c p₀ b) (Y₀ : Finset (Fin K × Fin H)) : Type := {x // x ∈ D.X₀} ⊕ {p // p ∈ Y₀}
/-- Centre slot of a bundle. -/
def shB : XB D Y₀ → Fin 4 × Fin H := Sum.elim Subtype.val fun p => (1, p.1.2)

/-- Slot or bundle of a request. -/
def slB (D : Fam P H n r c p₀ b) (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H)) (ρ : D.R) (q : D.Req ⊕ S) (ω : D.J → Fin H) : Option (XB D Y₀) :=
  Sum.elim (fun q => (D.sl ρ q ω).map .inl) (fun s => (hb ρ s).bind fun a => if h : (a, ω (v s)) ∈ Y₀ then some (.inr ⟨_, h⟩) else none) q

omit [Fintype S] in
theorem slB_ll {ρ : D.R} {q ω x} : slB D v hb Y₀ ρ (.inl q) ω = some (.inl x) ↔ (D.f ρ q).slot ω = some x.1 := by
  unfold slB; simp [D.sl_some]
omit [Fintype S] in
theorem slB_lr {ρ : D.R} {q ω p} : slB D v hb Y₀ ρ (.inl q) ω ≠ some (.inr p) := by unfold slB; simp
omit [Fintype S] in
theorem slB_rl {ρ : D.R} {s ω x} : slB D v hb Y₀ ρ (.inr s) ω ≠ some (.inl x) := by
  unfold slB; dsimp only [Sum.elim_inr]
  rcases hb ρ s with _ | a
  · simp
  · simp only [Option.some_bind]; split_ifs <;> simp
omit [Fintype S] in
theorem slB_rr {ρ : D.R} {s ω p} : slB D v hb Y₀ ρ (.inr s) ω = some (.inr p) ↔ hb ρ s = some p.1.1 ∧ ω (v s) = p.1.2 := by
  obtain ⟨⟨a', y⟩, hp⟩ := p
  unfold slB; dsimp only [Sum.elim_inr]
  rcases hb ρ s with _ | a
  · simp
  · simp only [Option.some_bind, Option.some.injEq]
    constructor
    · intro h
      split_ifs at h with h1
      have := congrArg Subtype.val (Sum.inr_injective (Option.some.inj h))
      exact Prod.mk.inj this
    · rintro ⟨rfl, rfl⟩; rw [dif_pos hp]

omit [Fintype S] in
theorem slB_sh {ρ : D.R} {q ω x} (h : slB D v hb Y₀ ρ q ω = some x) : (fB D v hb ρ q).slot ω = some (shB x) := by
  rcases q with q | s <;> rcases x with x | p
  · exact slB_ll.1 h
  · exact (slB_lr h).elim
  · exact (slB_rl h).elim
  · obtain ⟨h1, h2⟩ := slB_rr.1 h
    unfold fB shB; dsimp only [Sum.elim_inr]; rw [h1, ← h2]; rfl

theorem fB_tie (B : HBun D v hb Y₀ avB txB pxB) {ρ : D.R} {q q' : D.Req ⊕ S} (h : (fB D v hb ρ q).Tie (fB D v hb ρ q')) : ∃ q₁ q₁', q = .inl q₁ ∧ q' = .inl q₁' ∧ (D.f ρ q₁).Tie (D.f ρ q₁') := by
  have key : ∀ {q q' : D.Req ⊕ S} {k i σ e}, fB D v hb ρ q = .lab k i → fB D v hb ρ q' = .fix i σ e → ∃ q₁ q₁', q = .inl q₁ ∧ q' = .inl q₁' := fun {q q' k i σ e} h1 h2 => by
    rcases q' with q' | s'
    · rcases q with q | s
      · exact ⟨q, q', rfl, rfl⟩
      · obtain ⟨a, h3, rfl⟩ := fB_lab h1; exact absurd h2 (B.fix ρ s a h3 q' σ e)
    · rcases fB_or (v := v) (hb := hb) ρ s' with h3 | ⟨a, -, h3⟩ <;> rw [h3] at h2 <;> cases h2
  rcases h.fix with ⟨k, i, σ, e, h1, h2⟩ | ⟨k, i, σ, e, h1, h2⟩
  · obtain ⟨q₁, q₁', rfl, rfl⟩ := key h1 h2; exact ⟨q₁, q₁', rfl, rfl, h⟩
  · obtain ⟨q₁', q₁, rfl, rfl⟩ := key h2 h1; exact ⟨q₁, q₁', rfl, rfl, h⟩

/-- Bad outcomes, also for the bundles. -/
def badB (D : Fam P H n r c p₀ b) (v : S → D.J) (hb : D.R → S → Option (Fin K)) (Y₀ : Finset (Fin K × Fin H)) (ρ : D.R) (ω : D.J → Fin H) : Prop := D.bad ρ ω ∨ ∃ s a, hb ρ s = some a ∧ (a, ω (v s)) ∉ Y₀

theorem badB_le (B : HBun D v hb Y₀ avB txB pxB) {z : ℝ} (ht : D.Tame z) (b0 : 0 < b) (hc : 1 ≤ c) (ρ : D.R) : pr (D.p ρ) (badB D v hb Y₀ ρ) ≤ 6*r*c^2/b := by
  have s0 : 0 ≤ c/b := by positivity
  have h1 : pr (D.p ρ) (fun ω => ∃ s a, hb ρ s = some a ∧ (a, ω (v s)) ∉ Y₀) ≤ r*(c/b) := by
    refine (pr_exists _ _).trans ((sum_le_sum (g := fun _ => c/b) fun s _ => ?_).trans ?_)
    · rcases h : hb ρ s with _ | a
      · exact ((congrArg _ (funext fun ω => ch_not fun ⟨a, h2, _⟩ => by cases h2)).trans (constant (D.p ρ) 0)).trans_le s0
      · exact (pr_mono fun ω ⟨a', h2, h3⟩ => by cases h2; exact h3).trans (B.sup ρ s a h)
    · rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_left _ _).trans B.cQ)) s0
  refine (pr_or _ _).trans ((add_le_add (Fam.bad_le ht b0 hc ρ) h1).trans ?_)
  have h2 : (r:ℝ)*(c/b) ≤ r*c^2/b := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)) b0.le
  refine (add_le_add_left h2 _).trans (le_of_eq ?_); ring

/-- **The family with bundles as a system.** -/
def sysB (B : HBun D v hb Y₀ avB txB pxB) (b0 : 0 < b) (hc : 1 ≤ c) (hr : 1 ≤ r) {z : ℝ} (ht : D.Tame z) : Sys P n r (6*r^3*c^3) p₀ z b where
  R := D.R
  Req := D.Req ⊕ S
  X := XB D Y₀
  Ω := D.J → Fin H
  fR := inferInstance
  fQ := inferInstance
  fX := inferInstance
  fΩ := inferInstance
  ℓ := D.p
  sl := slB D v hb Y₀
  bd := badB D v hb Y₀
  cls := D.cls
  av := Sum.elim (fun x => D.av x.1) fun p => avB p.1
  tx := Sum.elim (fun x => D.tx x.1) fun p => txB p.1
  px := Sum.elim (fun x => D.px x.1) fun p => pxB p.1
  cR := D.cR
  cX := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.cast_add]; exact B.cX
  cQ := by rw [Fintype.card_sum]; exact B.cQ
  p0 x := by rcases x with x | p; exacts [D.p0 _ x.2, B.p0 _ p.2]
  p1 x := by rcases x with x | p; exacts [D.p1 _ x.2, B.p1 _ p.2]
  dep x := by rcases x with x | p; exacts [D.dep _ x.2, B.dep _ p.2]
  mn x := by rcases x with x | p; exacts [D.mn _ x.2, B.mn _ p.2]
  txc x := by rcases x with x | p; exacts [D.txc _ x.2, B.txc _ p.2]
  few t := by
    refine le_trans ?_ (B.few t)
    have e : (univ.filter fun x : XB D Y₀ => t ∈ Sum.elim (fun x : {x // x ∈ D.X₀} => D.tx x.1) (fun p : {p // p ∈ Y₀} => txB p.1) x) =
        ((univ.filter fun x : {x // x ∈ D.X₀} => t ∈ D.tx x.1).image Sum.inl) ∪ ((univ.filter fun p : {p // p ∈ Y₀} => t ∈ txB p.1).image Sum.inr) := by
      ext x; rcases x with x | p <;> simp
    rw [e]
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
    · exact card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_filter.2 ⟨x.2, (mem_filter.1 (mem_coe.1 hx)).2⟩)) Subtype.val_injective.injOn
    · exact card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_filter.2 ⟨x.2, (mem_filter.1 (mem_coe.1 hx)).2⟩)) Subtype.val_injective.injOn
  bad ρ := (badB_le B ht b0 hc ρ).trans (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hr) (by norm_num)) (by norm_num)) (pow_le_pow_right₀ hc (by norm_num)) (by positivity) (by positivity)) b0.le)
  one ρ q x := by
    refine (pr_mono fun ω h => slB_sh h).trans (((D.spr ρ).one (by positivity) (fB_ind B ρ) q (shB x)).trans ?_)
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : c^2 ≤ c^3 := pow_le_pow_right₀ hc (by norm_num)
    have h3 : c^3 ≤ r^3*c^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1)
    rw [show c*(2*(c/b)) = 2*c^2/b by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg c]) b0.le
  tie ρ q q' := (fB D v hb ρ q).Tie (fB D v hb ρ q')
  tv ρ q q' ω x h h1 h2 := by
    obtain ⟨q₁, q₁', rfl, rfl, h'⟩ := fB_tie B h
    rcases x with x | p
    · exact (D.sys b0 hc hr ht).tv ρ q₁ q₁' ω x h' (D.sl_some.2 (slB_ll.1 h1)) (D.sl_some.2 (slB_ll.1 h2))
    · exact slB_lr h1
  tc ρ := by
    refine ((pr_mono fun ω h => ?_).trans ((D.sys b0 hc hr ht).tc ρ)).trans (div_le_div_of_nonneg_right (by have : 0 ≤ (r:ℝ)^3*c^3 := by positivity
                                                                                                            linarith) b0.le)
    obtain ⟨q, q', h1, x, y, h2, h3, h4⟩ := h
    obtain ⟨q₁, q₁', rfl, rfl, h'⟩ := fB_tie B h1
    rcases x with x | p
    · rcases y with y | p'
      · exact ⟨q₁, q₁', h', x, y, D.sl_some.2 (slB_ll.1 h2), D.sl_some.2 (slB_ll.1 h3), h4⟩
      · exact (slB_lr h3).elim
    · exact (slB_lr h2).elim
  tl x y := by
    have z0 : 0 ≤ z := (sum_nonneg fun ρ _ => pr_nn _).trans (ht.2.2 (shB x) (shB y))
    refine (sum_le_sum fun ρ _ => pr_mono fun ω h => ?_).trans (ht.2.2 (shB x) (shB y))
    obtain ⟨q, q', h1, h2, h3⟩ := h
    obtain ⟨q₁, q₁', rfl, rfl, h'⟩ := fB_tie B h1
    exact ⟨q₁, q₁', h', slB_sh h2, slB_sh h3⟩
  two ρ q q' x y hq hn := by
    refine (pr_mono fun ω h => ⟨slB_sh h.1, slB_sh h.2⟩).trans (((D.spr ρ).two (by positivity) (fB_ind B ρ) hq hn (shB x) (shB y)).trans ?_)
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h3 : c^3 ≤ r^3*c^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1)
    rw [show c*(4*(c/b)^2) = 4*c^3/b^2 by ring]
    exact div_le_div_of_nonneg_right (by have : 0 ≤ c^3 := by positivity
                                         linarith) (by positivity)
  cap x := by
    rcases x with x | p
    · refine le_trans (sum_le_sum fun ρ _ => ?_) (D.cap _ x.2)
      rw [Fintype.sum_sum_type]
      have e2 : ∑ s, pr (D.p ρ) (fun ω => slB D v hb Y₀ ρ (.inr s) ω = some (.inl x)) = 0 := sum_eq_zero fun s _ => (congrArg _ (funext fun ω => ch_not slB_rl)).trans (constant _ _)
      rw [e2, add_zero]
      exact (sum_congr rfl fun q _ => by simp only [slB_ll]).le
    · refine le_trans (sum_le_sum fun ρ _ => ?_) (B.cap _ p.2)
      rw [Fintype.sum_sum_type]
      have e2 : ∑ q, pr (D.p ρ) (fun ω => slB D v hb Y₀ ρ (.inl q) ω = some (.inr p)) = 0 := sum_eq_zero fun s _ => (congrArg _ (funext fun ω => ch_not slB_lr)).trans (constant _ _)
      rw [e2, zero_add]
      exact (sum_congr rfl fun q _ => by simp only [slB_rr]).le

end

/-- No bundles. -/
theorem noHBun (hr : 0 ≤ r*b) (hb : 0 ≤ b) : HBun (noFam P H n r c p₀ hb) (K := K) (S := Empty) (fun s => s.elim) (fun _ s => s.elim) ∅ (fun _ _ => False) (fun _ => ∅) (fun _ => 0) where
  inj s := s.elim
  cX := by show (((∅ : Finset (Fin 4 × Fin H)).card : ℕ) : ℝ) + _ ≤ _; simpa using hr
  cQ := by show Fintype.card Empty + _ ≤ _; simp
  p0 p h := absurd h (not_mem_empty _)
  p1 p h := absurd h (not_mem_empty _)
  dep p h := absurd h (not_mem_empty _)
  mn p h := absurd h (not_mem_empty _)
  txc p h := absurd h (not_mem_empty _)
  few t := by show ((∅ : Finset (Fin 4 × Fin H)).filter _).card + _ ≤ _; simp
  lab ρ := ρ.elim
  fix ρ := ρ.elim
  sup ρ := ρ.elim
  cap p h := absurd h (not_mem_empty _)

end LargeTrees.LongChains
