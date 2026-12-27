import LargeTrees.LongChains.Finish.MissingLengths

/-!
# Classes 3/4: links from rows to labels that are already fixed

`Fam.con`: a family without fixed labels gets one more request for every `s : S`: the distance of the variable `v s` to the label `fx ρ s`, if there is one. `ConOk`: what has to be checked. **`con_tame`**: the new family is `Tame`:
a label and its distance to a fixed label use the same trials only for a bounded number of labels (`col`), and few rows are linked to one fixed label (`deg`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ}

/-- Request of a link to a fixed label. -/
def Fam.cq (D : Fam P H n r c p₀ b) {S : Type} (v : S → D.J) (fx : D.R → S → Option ℤ) (ρ : D.R) (s : S) : Rq D.J := (fx ρ s).elim .no fun e => .fix (v s) none e

/-- **What the links to fixed labels need.** `tz`: trials of the slots, `z`: weight of a pair of slots. -/
structure Fam.ConOk (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] (v : S → D.J) (fx : D.R → S → Option ℤ) (tz : Fin 4 × Fin H → Finset I) (z : ℝ) : Prop where
  free : D.Free
  inj : Function.Injective v
  cQ : Fintype.card D.Req + Fintype.card S ≤ r
  s0 : 0 ≤ c/b
  c1 : 1 ≤ c
  txc : ∀ x ∈ D.X₀, (tz x).card ≤ r
  few : ∀ t, (D.X₀.filter fun x => t ∈ tz x).card ≤ r
  dep : ∀ x ∈ D.X₀, Depends (tz x) fun ω => ch (D.av x ω)
  rng : ∀ ρ s e, fx ρ s = some e → 0 ≤ e ∧ e < H
  sup : ∀ ρ s e, fx ρ s = some e → pr (D.p ρ) (fun ω => ∃ x ∉ D.X₀, (Rq.fix (v s) none e).slot ω = some x) ≤ c/b
  cap : ∀ x ∈ D.X₀, D.load x + ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => (D.cq v fx ρ s).slot ω = some x) ≤ D.px x
  col : ∀ ρ s e, fx ρ s = some e → 2*(univ.filter fun x : Fin H => ∃ k d, k ≠ 3 ∧ ((x.1:ℤ) - e).natAbs = d.1 ∧ ¬ Disjoint (tz (k, x)) (tz (3, d))).card ≤ r^2
  deg : ∀ e : ℤ, 2*((univ.filter fun p : D.R × S => fx p.1 p.2 = some e).card * (c*(2*(c/b)))) ≤ z

variable {D : Fam P H n r c p₀ b} {S : Type} [Fintype S] {v : S → D.J} {fx : D.R → S → Option ℤ} {tz : Fin 4 × Fin H → Finset I} {z : ℝ}

omit [Fintype S] in
theorem cq_fix {ρ : D.R} {s : S} {i σ e} (h : D.cq v fx ρ s = .fix i σ e) : fx ρ s = some e ∧ v s = i ∧ σ = none := by
  unfold Fam.cq at h
  rcases h1 : fx ρ s with _ | e'
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h; exact ⟨rfl, rfl, rfl⟩

omit [Fintype S] in
theorem cq_no {ρ : D.R} {s : S} (h : ∀ e, fx ρ s ≠ some e) : D.cq v fx ρ s = .no := by
  unfold Fam.cq
  rcases h1 : fx ρ s with _ | e
  · rfl
  · exact absurd h1 (h e)

omit [Fintype S] in
theorem cq_or (ρ : D.R) (s : S) : D.cq v fx ρ s = .no ∨ ∃ e, fx ρ s = some e ∧ D.cq v fx ρ s = .fix (v s) none e := by
  rcases h1 : fx ρ s with _ | e
  · exact .inl (cq_no fun e => by rw [h1]; simp)
  · exact .inr ⟨e, rfl, by unfold Fam.cq; rw [h1]; rfl⟩

/-- **The family with links to fixed labels.** -/
def Fam.con (D : Fam P H n r c p₀ b) {S : Type} [Fintype S] {v : S → D.J} {fx : D.R → S → Option ℤ} {tz : Fin 4 × Fin H → Finset I} {z : ℝ} (h : D.ConOk v fx tz z) : Fam P H n r c p₀ b where
  R := D.R
  J := D.J
  Req := D.Req ⊕ S
  fR := D.fR
  fJ := D.fJ
  dJ := D.dJ
  fQ := inferInstance
  f ρ := Sum.elim (D.f ρ) (D.cq v fx ρ)
  p := D.p
  cls := D.cls
  W := D.W
  X₀ := D.X₀
  av := D.av
  tx := tz
  px := D.px
  cR := D.cR
  cX := D.cX
  cQ := by rw [Fintype.card_sum]; exact h.cQ
  p0 := D.p0
  p1 := D.p1
  dep := h.dep
  mn := D.mn
  txc := h.txc
  few := h.few
  ind ρ := by
    have g := D.ind ρ
    refine ⟨fun q q' k k' i h1 h2 => ?_, fun q i j σ τ h1 => ?_, fun q q' i j σ τ i' j' σ' τ' hq h1 h2 => ?_, fun q q' i σ e σ' e' h1 h2 => ?_⟩
    · rcases q with q | s <;> rcases q' with q' | s'
      · exact congrArg _ (g.lab q q' k k' i h1 h2)
      · rcases cq_or (v := v) (fx := fx) ρ s' with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h2) (by simp)
      · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h1) (by simp)
      · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h1) (by simp)
    · rcases q with q | s
      · exact g.ne q i j σ τ h1
      · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h1) (by simp)
    · rcases q with q | s <;> rcases q' with q' | s'
      · exact g.len q q' i j σ τ i' j' σ' τ' (fun h => hq (congrArg _ h)) h1 h2
      · rcases cq_or (v := v) (fx := fx) ρ s' with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h2) (by simp)
      · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h1) (by simp)
      · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, -, h3⟩ <;> exact absurd (h3.symm.trans h1) (by simp)
    · rcases q with q | s
      · exact absurd h1 (h.free ρ q i σ e)
      rcases q' with q' | s'
      · exact absurd h2 (h.free ρ q' i σ' e')
      · exact congrArg _ (h.inj ((cq_fix h1).2.1.trans (cq_fix h2).2.1.symm))
  spr := D.spr
  sup ρ q := by
    rcases q with q | s
    · exact D.sup ρ q
    · rcases cq_or (v := v) (fx := fx) ρ s with h3 | ⟨e, h2, h3⟩
      · refine le_of_eq_of_le ((congrArg _ (funext fun ω => ch_not ?_)).trans (constant (D.p ρ) 0)) h.s0
        rintro ⟨x, -, h4⟩
        rw [show Sum.elim (D.f ρ) (D.cq v fx ρ) (.inr s) = .no from h3] at h4
        exact absurd h4 (by simp [Rq.slot])
      · show pr (D.p ρ) (fun ω => ∃ x ∉ D.X₀, (D.cq v fx ρ s).slot ω = some x) ≤ _
        rw [h3]; exact h.sup ρ s e h2
  cap x hx := by
    refine le_of_eq_of_le ?_ (h.cap x hx)
    rw [Fam.load, ← sum_add_distrib]
    exact sum_congr rfl fun ρ _ => Fintype.sum_sum_type _

theorem con_load (h : D.ConOk v fx tz z) (x : Fin 4 × Fin H) : (D.con h).load x = D.load x + ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => (D.cq v fx ρ s).slot ω = some x) := by
  rw [Fam.load, Fam.load, ← sum_add_distrib]
  exact sum_congr rfl fun ρ _ => Fintype.sum_sum_type _

theorem con_load_ge (h : D.ConOk v fx tz z) (x : Fin 4 × Fin H) : D.load x ≤ (D.con h).load x := by
  rw [con_load]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _)

/-- A variable seldom has a given value. -/
theorem var_eq (D : Fam P H n r c p₀ b) (ρ : D.R) (i : D.J) (x : Fin H) : pr (D.p ρ) (fun ω => ω i = x) ≤ c*(2*(c/b)) :=
  (pr_mono fun ω h => by have := congrArg Fin.val h; unfold fxl vl; dsimp only; omega).trans ((D.spr ρ).fl_eq i none 0 x.1)

/-- A label and its distance to a fixed label. -/
theorem con_tie (h : D.ConOk v fx tz z) {ρ : D.R} {q q' : D.Req ⊕ S} (ht : ((D.con h).f ρ q).Tie ((D.con h).f ρ q')) {ω : D.J → Fin H} {x y : Fin 4 × Fin H} (hx : ((D.con h).f ρ q).slot ω = some x) (hy : ((D.con h).f ρ q').slot ω = some y) :
    ∃ s e, fx ρ s = some e ∧ ((x.1 ≠ 3 ∧ x.2 = ω (v s) ∧ y.1 = 3 ∧ ((x.2.1:ℤ) - e).natAbs = y.2.1) ∨ (x.1 = 3 ∧ y.2 = ω (v s) ∧ y.1 ≠ 3 ∧ ((y.2.1:ℤ) - e).natAbs = x.2.1)) := by
  have key : ∀ {k i σ e} {q : D.Req ⊕ S} {x y : Fin 4 × Fin H}, (Rq.lab k i : Rq D.J).slot ω = some x → (D.con h).f ρ q = .fix i σ e → (Rq.fix i σ e : Rq D.J).slot ω = some y →
      ∃ s, fx ρ s = some e ∧ x.1 ≠ 3 ∧ x.2 = ω (v s) ∧ y.1 = 3 ∧ ((x.2.1:ℤ) - e).natAbs = y.2.1 := fun {k i σ e q x y} h1 h2 h3 => by
    rcases q with q | s
    · exact absurd h2 (h.free ρ q i σ e)
    obtain ⟨g1, g2, g3⟩ := cq_fix (show D.cq v fx ρ s = .fix i σ e from h2)
    subst g2 g3
    have e1 : (k.castSucc, ω (v s)) = x := Option.some.inj h1
    subst e1
    unfold Rq.slot at h3; dsimp only at h3
    split_ifs at h3 with h4
    have e2 := Option.some.inj h3
    subst e2
    exact ⟨s, g1, fun h5 => by have := congrArg Fin.val h5; have := k.2; simp at *; omega, rfl, rfl, rfl⟩
  rcases ht.fix with ⟨k, i, σ, e, h1, h2⟩ | ⟨k, i, σ, e, h1, h2⟩
  · rw [h1] at hx
    obtain ⟨s, g1, g2, g3, g4, g5⟩ := key hx h2 (by rwa [h2] at hy)
    exact ⟨s, e, g1, .inl ⟨g2, g3, g4, g5⟩⟩
  · rw [h2] at hy
    obtain ⟨s, g1, g2, g3, g4, g5⟩ := key hy h1 (by rwa [h1] at hx)
    exact ⟨s, e, g1, .inr ⟨g4, g3, g2, g5⟩⟩

/-- **The new family is tame.** -/
theorem con_tame (h : D.ConOk v fx tz z) (hr : 1 ≤ r) (b0 : 0 < b) : (D.con h).Tame z := by
  have c0 : 0 ≤ c := zero_le_one.trans h.c1
  have t0 : 0 ≤ c*(2*(c/b)) := by have := h.s0; positivity
  refine ⟨fun ρ => ?_, fun ρ q i σ e hq => ?_, fun x y => ?_⟩
  · -- equal trials
    obtain ⟨B, hB⟩ : ∃ B : S → Finset (Fin H), B = fun s => (fx ρ s).elim ∅ fun e => univ.filter fun x : Fin H => ∃ k d, k ≠ 3 ∧ ((x.1:ℤ) - e).natAbs = d.1 ∧ ¬ Disjoint (tz (k, x)) (tz (3, d)) := ⟨_, rfl⟩
    have h1 (s : S) : pr (D.p ρ) (fun ω => ω (v s) ∈ B s) ≤ r^2*(c*(c/b)) := by
      have h2 : pr (D.p ρ) (fun ω => ω (v s) ∈ B s) ≤ (B s).card * (c*(2*(c/b))) := by
        refine (pr_mono fun ω hω => ?_).trans ((pr_exists (D.p ρ) fun (x : {x // x ∈ B s}) ω => ω (v s) = x.1).trans ?_)
        · exact ⟨⟨_, hω⟩, rfl⟩
        · refine (sum_le_sum fun x _ => var_eq D ρ (v s) x.1).trans_eq ?_
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h3 : 2*(B s).card ≤ r^2 := by
        rw [hB]; dsimp only
        rcases h4 : fx ρ s with _ | e
        · simp
        · exact h.col ρ s e h4
      have h3' : 2*((B s).card : ℝ) ≤ r^2 := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_right h3' (mul_nonneg c0 h.s0)
      linarith
    refine (pr_mono fun ω hω => ?_).trans ((pr_exists (D.p ρ) fun (s : S) ω => ω (v s) ∈ B s).trans ((sum_le_sum fun s _ => h1 s).trans ?_))
    · obtain ⟨q, q', ht, x, -, y, -, h2, h3, h4⟩ := hω
      obtain ⟨s, e, g1, g⟩ := con_tie h ht h2 h3
      refine ⟨s, ?_⟩
      rw [hB]; dsimp only; rw [g1]
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases g with ⟨g0, g3, g4, g5⟩ | ⟨g2, g3, g0, g5⟩
      · exact ⟨x.1, y.2, g0, g3 ▸ g5, by rw [← g3, ← g4]; exact h4⟩
      · exact ⟨y.1, x.2, g0, g3 ▸ g5, by rw [← g3, ← g2]; exact fun h5 => h4 h5.symm⟩
    · rw [sum_const, card_univ, nsmul_eq_mul]
      have h5 : (Fintype.card S : ℝ) ≤ r := Nat.cast_le.2 ((Nat.le_add_left _ _).trans h.cQ)
      have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
      calc (Fintype.card S : ℝ) * (r^2*(c*(c/b))) ≤ r * (r^2*(c*(c/b))) := mul_le_mul_of_nonneg_right h5 (by have := h.s0; positivity)
        _ = r^3*c^2/b := by ring
        _ ≤ r^3*c^3/b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.c1 (by norm_num)) (by positivity)) b0.le
  · -- distances are below `H`
    rcases q with q | s
    · exact absurd hq (h.free ρ q i σ e)
    obtain ⟨g1, -, g3⟩ := cq_fix (show D.cq v fx ρ s = .fix i σ e from hq)
    subst g3
    have g4 := h.rng ρ s e g1
    refine le_of_eq_of_le ((congrArg _ (funext fun ω => ch_not ?_)).trans (constant (D.p ρ) 0)) h.s0
    have := (ω i).2
    unfold fxl vl; dsimp only; omega
  · -- one pair of slots
    obtain ⟨u, w, huw⟩ : ∃ u w : Fin H, ∀ ρ (ω : D.J → Fin H), (∃ q q', ((D.con h).f ρ q).Tie ((D.con h).f ρ q') ∧ ((D.con h).f ρ q).slot ω = some x ∧ ((D.con h).f ρ q').slot ω = some y) →
        ∃ s, ω (v s) = u ∧ (fx ρ s = some ((u.1:ℤ) + w.1) ∨ fx ρ s = some ((u.1:ℤ) - w.1)) := by
      have key : ∀ {ρ} {s : S} {e : ℤ} {u w : Fin H}, fx ρ s = some e → ((u.1:ℤ) - e).natAbs = w.1 → fx ρ s = some ((u.1:ℤ) + w.1) ∨ fx ρ s = some ((u.1:ℤ) - w.1) := fun {ρ s e u w} g1 g2 => by
        by_cases g3 : e ≤ u.1
        · right; rw [g1]; congr 1; omega
        · left; rw [g1]; congr 1; omega
      by_cases hx : x.1 = 3
      · refine ⟨y.2, x.2, fun ρ ω ⟨q, q', h1, h2, h3⟩ => ?_⟩
        obtain ⟨s, e, g1, ⟨g2, -⟩ | ⟨-, g3, -, g5⟩⟩ := con_tie h h1 h2 h3
        · exact absurd hx g2
        · exact ⟨s, g3.symm, key g1 g5⟩
      · refine ⟨x.2, y.2, fun ρ ω ⟨q, q', h1, h2, h3⟩ => ?_⟩
        obtain ⟨s, e, g1, ⟨-, g3, -, g5⟩ | ⟨g2, -⟩⟩ := con_tie h h1 h2 h3
        · exact ⟨s, g3.symm, key g1 g5⟩
        · exact absurd g2 hx
    obtain ⟨t, ht⟩ : ∃ t, t = c*(2*(c/b)) := ⟨_, rfl⟩
    have one (ρ : D.R) : pr (D.p ρ) (fun ω => ∃ q q', ((D.con h).f ρ q).Tie ((D.con h).f ρ q') ∧ ((D.con h).f ρ q).slot ω = some x ∧ ((D.con h).f ρ q').slot ω = some y) ≤
        ∑ s, ((if fx ρ s = some ((u.1:ℤ) + w.1) then t else 0) + if fx ρ s = some ((u.1:ℤ) - w.1) then t else 0) := by
      refine (pr_mono fun ω hω => huw ρ ω hω).trans ((pr_exists _ _).trans (sum_le_sum fun s _ => ?_))
      have h1 := var_eq D ρ (v s) u
      rw [← ht] at h1 t0
      by_cases a1 : fx ρ s = some ((u.1:ℤ) + w.1)
      · rw [if_pos a1]
        exact ((pr_mono fun ω hω => hω.1).trans h1).trans (le_add_of_nonneg_right (by split_ifs; exacts [t0, le_rfl]))
      · by_cases a2 : fx ρ s = some ((u.1:ℤ) - w.1)
        · rw [if_neg a1, if_pos a2, zero_add]; exact (pr_mono fun ω hω => hω.1).trans h1
        · rw [if_neg a1, if_neg a2, add_zero]
          exact ((congrArg _ (funext fun ω => ch_not fun hω => hω.2.elim a1 a2)).trans (constant (D.p ρ) 0)).le
    refine (sum_le_sum fun ρ _ => one ρ).trans ?_
    rw [← Fintype.sum_prod_type (f := fun p : D.R × S => (if fx p.1 p.2 = some ((u.1:ℤ) + w.1) then t else 0) + if fx p.1 p.2 = some ((u.1:ℤ) - w.1) then t else 0), sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := h.deg ((u.1:ℤ) + w.1); have h2 := h.deg ((u.1:ℤ) - w.1)
    rw [← ht] at h1 h2; linarith

/-- Shape of a family: rows, unknowns, requests. -/
structure Shp where
  R : Type
  J : Type
  Req : Type
  f : R → Req → Rq J

def Fam.shp {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ} (D : Fam P H n r c p₀ b) : Shp := ⟨D.R, D.J, D.Req, D.f⟩

end LargeTrees.LongChains
