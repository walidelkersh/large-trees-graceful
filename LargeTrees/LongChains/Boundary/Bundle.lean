import LargeTrees.LongChains.Boundary.Families

/-!
# Classes 3/4: the bundle of the boundary rows, general form

`Fk`: gadget centres `C` with edges `F` between them, and a path of `n` packets that carries both flanks `fl (c, σ)` of every centre; all other packets of the path are ordinary. **`Fk.bun`**: the bundle; `bun_ok`;
`bun_lab`, `bun_len`: its label and length weights in terms of centres and path only.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

structure Fk (C F : Type) where
  ac : C → ℕ
  sc : C → Bool
  e1 : F → C
  e2 : F → C
  n : ℕ
  ap : ℕ → ℕ
  fl : C × Bool → ℕ

variable {C F : Type}

structure Fk.Ok (X : Fk C F) (A : ℕ) : Prop where
  ac1 : ∀ c, 1 ≤ X.ac c ∧ X.ac c ≤ A
  ap1 : ∀ p, 1 ≤ X.ap p ∧ X.ap p ≤ A
  flt : ∀ x, X.fl x < X.n
  gap : ∀ x y, X.fl x ≤ X.fl y + 2 → X.fl y ≤ X.fl x + 2 → x = y
  fs : ∀ c σ, X.ap (X.fl (c, σ)) = X.ac c
  par : ∀ c σ, decide (X.fl (c, σ) % 2 = 1) = !X.sc c
  es : ∀ e, X.sc (X.e2 e) = !X.sc (X.e1 e)
  einj : ∀ e e', e ≠ e' → ¬ ((X.e1 e = X.e1 e' ∧ X.e2 e = X.e2 e') ∨ (X.e1 e = X.e2 e' ∧ X.e2 e = X.e1 e'))

/-- Packets of the bundle other than flanks. -/
abbrev Fk.J (X : Fk C F) : Type := C ⊕ {p : Fin X.n // ¬ ∃ x, X.fl x = p}

/-- Packet at a position of the path: flank of a centre, or ordinary. -/
def Fk.loc (X : Fk C F) (p : Fin X.n) : X.J × Option Bool := if h : ∃ x, X.fl x = p then (.inl h.choose.1, some h.choose.2) else (.inr ⟨p, h⟩, none)

def Fk.bun (X : Fk C F) : Bun X.J (F ⊕ Fin (X.n-1)) where
  a := Sum.elim X.ac fun p => X.ap p.1
  sd := Sum.elim X.sc fun p => decide (p.1.1 % 2 = 1)
  ce := fun j => j.isLeft
  l := Sum.elim (fun e => .inl (X.e1 e)) fun p => (X.loc ⟨p, by omega⟩).1
  r := Sum.elim (fun e => .inl (X.e2 e)) fun p => (X.loc ⟨p+1, by omega⟩).1
  σ := Sum.elim (fun _ => none) fun p => (X.loc ⟨p, by omega⟩).2
  τ := Sum.elim (fun _ => none) fun p => (X.loc ⟨p+1, by omega⟩).2

variable {X : Fk C F} {A : ℕ}

theorem Fk.Ok.loc_fl (ok : X.Ok A) {p : Fin X.n} {c : C} {σ : Bool} (h : X.fl (c, σ) = p) : X.loc p = (.inl c, some σ) := by
  have hx : ∃ x, X.fl x = p := ⟨_, h⟩
  have e : hx.choose = (c, σ) := ok.gap _ _ (by rw [hx.choose_spec, h]; omega) (by rw [hx.choose_spec, h]; omega)
  unfold loc; rw [dif_pos hx, e]

theorem Fk.loc_or {p : Fin X.n} (h : ¬ ∃ x, X.fl x = p) : X.loc p = (.inr ⟨p, h⟩, none) := dif_neg h

theorem Fk.Ok.loc_sd (ok : X.Ok A) (p : Fin X.n) : (X.bun.sd (X.loc p).1 ^^ decide ((X.loc p).2 ≠ none)) = decide (p.1 % 2 = 1) := by
  by_cases h : ∃ x, X.fl x = p
  · obtain ⟨⟨c, σ⟩, h⟩ := h
    rw [ok.loc_fl h, ← h, ok.par]
    show (X.sc c ^^ decide (some σ ≠ none)) = _
    simp
  · rw [loc_or h]
    show (decide (p.1 % 2 = 1) ^^ decide ((none : Option Bool) ≠ none)) = _
    simp

theorem Fk.Ok.loc_a (ok : X.Ok A) (p : Fin X.n) : X.bun.a (X.loc p).1 = X.ap p := by
  by_cases h : ∃ x, X.fl x = p
  · obtain ⟨⟨c, σ⟩, h⟩ := h
    rw [ok.loc_fl h, ← h, ok.fs]; rfl
  · rw [loc_or h]; rfl

/-- Equal packets at two positions. -/
theorem Fk.Ok.loc_eq (ok : X.Ok A) {p p' : Fin X.n} (h : (X.loc p).1 = (X.loc p').1) : p = p' ∨ (∃ x, X.fl x = p) ∧ ∃ x, X.fl x = p' := by
  by_cases h1 : ∃ x, X.fl x = p <;> by_cases h2 : ∃ x, X.fl x = p'
  · exact .inr ⟨h1, h2⟩
  · obtain ⟨⟨c, σ⟩, h1⟩ := h1; rw [ok.loc_fl h1, loc_or h2] at h; cases h
  · obtain ⟨⟨c, σ⟩, h2⟩ := h2; rw [ok.loc_fl h2, loc_or h1] at h; cases h
  · rw [loc_or h1, loc_or h2] at h; exact .inl (congrArg Subtype.val (Sum.inr.inj h))

theorem Fk.Ok.near (ok : X.Ok A) {p p' : Fin X.n} (h1 : ∃ x, X.fl x = p) (h2 : ∃ x, X.fl x = p') (h : p.1 ≤ p'.1 + 2) (h' : p'.1 ≤ p.1 + 2) : p = p' := by
  obtain ⟨x, h1⟩ := h1; obtain ⟨x', h2⟩ := h2
  have := ok.gap x x' (by omega) (by omega)
  exact Fin.ext (by rw [← h1, ← h2, this])

theorem Fk.Ok.bun_ok (ok : X.Ok A) : X.bun.Ok A where
  a1 i := by rcases i with c | p; exacts [ok.ac1 c, ok.ap1 _]
  ne e := by
    rcases e with e | p
    · intro h
      have h1 : X.e1 e = X.e2 e := Sum.inl.inj h
      have h2 := ok.es e
      rw [← h1] at h2; revert h2; cases X.sc (X.e1 e) <;> decide
    · intro h
      rcases ok.loc_eq h with h1 | ⟨h1, h2⟩
      · have := congrArg Fin.val h1; dsimp only at this; omega
      · have := congrArg Fin.val (ok.near h1 h2 (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega
  side e := by
    rcases e with e | p
    · show (X.sc (X.e2 e) ^^ decide ((none : Option Bool) ≠ none)) = !(X.sc (X.e1 e) ^^ decide ((none : Option Bool) ≠ none))
      rw [ok.es]; simp
    · refine (ok.loc_sd ⟨p+1, by omega⟩).trans (Eq.trans ?_ (congrArg not (ok.loc_sd ⟨p, by omega⟩)).symm)
      dsimp only
      rcases Nat.mod_two_eq_zero_or_one p.1 with h | h
      · have : (p.1+1) % 2 = 1 := by omega
        simp [h, this]
      · have : (p.1+1) % 2 = 0 := by omega
        simp [h, this]
  inj e e' hne := by
    have fp (e : F) (p : Fin (X.n-1)) (c c' : C) (h1 : Sum.inl c = (X.loc ⟨p, by omega⟩).1) (h2 : Sum.inl c' = (X.loc ⟨p+1, by omega⟩).1) : False := by
      have k (q : Fin X.n) (c : C) (h : Sum.inl c = (X.loc q).1) : ∃ x, X.fl x = q := by
        by_contra hq; rw [loc_or hq] at h; cases h
      have := congrArg Fin.val (ok.near (k _ _ h1) (k _ _ h2) (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega
    rcases e with e | p <;> rcases e' with e' | p'
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ok.einj e e' (fun h => hne (congrArg _ h)) (.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
      · exact ok.einj e e' (fun h => hne (congrArg _ h)) (.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact fp e p' _ _ h1 h2
      · exact fp e p' _ _ h2 h1
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact fp e' p _ _ h1.symm h2.symm
      · exact fp e' p _ _ h1.symm h2.symm
    · have hp : p.1 ≠ p'.1 := fun h => hne (congrArg _ (Fin.ext h))
      have b1 := p.2; have b2 := p'.2
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ok.loc_eq h1 with h3 | ⟨h3, -⟩
        · have e3 := congrArg Fin.val h3; dsimp only at e3; exact hp e3
        rcases ok.loc_eq h2 with h4 | ⟨h4, -⟩
        · have := congrArg Fin.val h4; dsimp only at this; omega
        have := congrArg Fin.val (ok.near h3 h4 (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega
      · rcases ok.loc_eq h1 with h3 | ⟨h3, h3'⟩
        · have e3 := congrArg Fin.val h3; dsimp only at e3
          rcases ok.loc_eq h2 with h4 | ⟨h4, h4'⟩
          · have := congrArg Fin.val h4; dsimp only at this; omega
          · have := congrArg Fin.val (ok.near h4 h4' (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega
        · rcases ok.loc_eq h2 with h4 | ⟨h4, h4'⟩
          · have e4 := congrArg Fin.val h4; dsimp only at e4
            have := congrArg Fin.val (ok.near h3 h3' (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega
          · have := congrArg Fin.val (ok.near h3 h4 (by dsimp only; omega) (by dsimp only; omega)); dsimp only at this; omega

variable [Fintype C] [Fintype F]

omit [Fintype F] in
/-- **Label weight of the bundle.** -/
theorem Fk.Ok.bun_lab (ok : X.Ok A) : ∑ j, (if X.bun.ce j then 3 else 1) / (X.bun.a j : ℝ) = ∑ c, 1/(X.ac c : ℝ) + ∑ p ∈ range X.n, 1/(X.ap p : ℝ) := by
  have h1 : ∑ p ∈ range X.n, 1/(X.ap p : ℝ) = ∑ p : {p : Fin X.n // ∃ x, X.fl x = p}, 1/(X.ap p.1 : ℝ) + ∑ p : {p : Fin X.n // ¬ ∃ x, X.fl x = p}, 1/(X.ap p.1 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range fun p => 1/(X.ap p : ℝ)]
    exact (Fintype.sum_subtype_add_sum_subtype (fun p : Fin X.n => ∃ x, X.fl x = p) fun p => 1/(X.ap p : ℝ)).symm
  let φ : C × Bool → {p : Fin X.n // ∃ x, X.fl x = p} := fun x => ⟨⟨X.fl x, ok.flt x⟩, x, rfl⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => ?_, fun ⟨p, x, hx⟩ => ⟨x, Subtype.ext (Fin.ext hx)⟩⟩
    have h2 : X.fl x = X.fl y := congrArg (fun z => z.1.1) h
    exact ok.gap x y (by omega) (by omega)
  have h2 : ∑ p : {p : Fin X.n // ∃ x, X.fl x = p}, 1/(X.ap p.1 : ℝ) = 2 * ∑ c, 1/(X.ac c : ℝ) := by
    rw [← hφ.sum_comp fun p => 1/(X.ap p.1 : ℝ), Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    show ∑ σ, 1/(X.ap (X.fl (c, σ)) : ℝ) = _
    simp only [ok.fs, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Fintype.sum_sum_type, h1, h2]
  have h3 : ∑ c : C, (if X.bun.ce (.inl c) then 3 else 1) / (X.bun.a (.inl c) : ℝ) = 3 * ∑ c, 1/(X.ac c : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by rw [if_pos (show X.bun.ce (.inl c) from rfl), mul_one_div]; rfl
  have h4 : ∑ p : {p : Fin X.n // ¬ ∃ x, X.fl x = p}, (if X.bun.ce (.inr p) then 3 else 1) / (X.bun.a (.inr p) : ℝ) = ∑ p : {p : Fin X.n // ¬ ∃ x, X.fl x = p}, 1/(X.ap p.1 : ℝ) :=
    sum_congr rfl fun p _ => by rw [if_neg (show ¬ X.bun.ce (.inr p) from Bool.false_ne_true)]; rfl
  rw [h3, h4]; ring

omit [Fintype F] in
/-- Weight of the centres. -/
theorem Fk.bun_cen : ∑ j, (if X.bun.ce j then 1 else 0) / (X.bun.a j : ℝ) = ∑ c, 1/(X.ac c : ℝ) := by
  rw [Fintype.sum_sum_type]
  have h4 : ∑ p : {p : Fin X.n // ¬ ∃ x, X.fl x = p}, (if X.bun.ce (.inr p) then 1 else 0) / (X.bun.a (.inr p) : ℝ) = 0 :=
    sum_eq_zero fun p _ => by rw [if_neg (show ¬ X.bun.ce (.inr p) from Bool.false_ne_true), zero_div]
  rw [h4, add_zero]
  exact sum_congr rfl fun c _ => by rw [if_pos (show X.bun.ce (.inl c) from rfl)]; rfl

omit [Fintype C] in
/-- **Length weight of the bundle.** -/
theorem Fk.Ok.bun_len (ok : X.Ok A) : ∑ e, 1/((X.bun.a (X.bun.l e) : ℝ) + X.bun.a (X.bun.r e)) = ∑ e, 1/((X.ac (X.e1 e) : ℝ) + X.ac (X.e2 e)) + ∑ p ∈ range (X.n-1), 1/((X.ap p : ℝ) + X.ap (p+1)) := by
  rw [Fintype.sum_sum_type, ← Fin.sum_univ_eq_sum_range fun p => 1/((X.ap p : ℝ) + X.ap (p+1))]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun p _ => ?_)
  have h1 : X.bun.a (X.bun.l (.inr p)) = X.ap p := ok.loc_a ⟨p, by omega⟩
  have h2 : X.bun.a (X.bun.r (.inr p)) = X.ap (p+1) := ok.loc_a ⟨p+1, by omega⟩
  rw [h1, h2]
end LargeTrees.LongChains
