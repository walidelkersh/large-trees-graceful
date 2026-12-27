import LargeTrees.LongChains.Rows.StringsInRow

/-!
# Classes 3/4: a main row with its strings

A row = main variables `J₀` with any law `C`, and strings `St`; the string `s` is attached to the main variable `an s`. Requests: labels (class `cla i`), main edges `ed`, and for each string its labels
(class 2 for the free end, a hole end, class 0 otherwise), inner edges, connecting edges and the edge to the main variable.
**`RowD.indep`**: the requests are independent. **`RowD.load_lab`**, **`RowD.load_len`**: loads of labels and lengths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Variables of a string: segment and windows. -/
abbrev SV (q L : ℕ) := Fin (q+13+1) ⊕ (Fin L × Fin (0+13+1))
/-- Edges inside a string: inner edges of the parts, and the edge in front of every window. -/
abbrev SL (q L : ℕ) := (Fin (q+13) ⊕ (Fin L × Fin (0+13))) ⊕ Fin L

variable {q L : ℕ}

/-- Order of the variables along the string. -/
def srk : SV q L → ℕ
  | .inl k => k
  | .inr (i, k) => q + 14 + 14*i.1 + k

def lo : SL q L → SV q L
  | .inl (.inl k) => .inl k.castSucc
  | .inl (.inr (i, k)) => .inr (i, k.castSucc)
  | .inr i => if h : i.1 = 0 then .inl (Fin.last _) else .inr (⟨i.1-1, by omega⟩, Fin.last _)

def hi : SL q L → SV q L
  | .inl (.inl k) => .inl k.succ
  | .inl (.inr (i, k)) => .inr (i, k.succ)
  | .inr i => .inr (i, 0)

def lstV (hL : 0 < L) : SV q L := .inr (⟨L-1, by omega⟩, Fin.last _)

theorem srk_lo (r : SL q L) : srk (lo r) = match r with | .inl (.inl k) => k.1 | .inl (.inr (i, k)) => q + 14 + 14*i.1 + k.1 | .inr i => q + 13 + 14*i.1 := by
  rcases r with (k | ⟨i, k⟩) | i
  · rfl
  · rfl
  · unfold lo; dsimp only; split_ifs with h
    · show q + 13 = _; dsimp only; omega
    · show q + 14 + 14*(i.1-1) + 13 = _; dsimp only; omega

theorem srk_hi (r : SL q L) : srk (hi r) = srk (lo r) + 1 := by
  rw [srk_lo]
  rcases r with (k | ⟨i, k⟩) | i
  · rfl
  · rfl
  · show q + 14 + 14*i.1 + 0 = _; dsimp only; omega

theorem lo_inj {r r' : SL q L} (h : srk (lo r) = srk (lo r')) : r = r' := by
  rw [srk_lo, srk_lo] at h
  rcases r with (k | ⟨i, k⟩) | i <;> rcases r' with (k' | ⟨i', k'⟩) | i' <;> dsimp only at h
  · rw [Fin.ext h]
  · have := k.2; omega
  · have := k.2; omega
  · have := k'.2; omega
  · have := k.2; have := k'.2
    have e1 : i = i' := Fin.ext (by omega)
    subst e1
    have e2 : k = k' := Fin.ext (by omega)
    rw [e2]
  · have := k.2; omega
  · have := k'.2; omega
  · have := k'.2; omega
  · rw [Fin.ext (show i.1 = i'.1 by omega)]

/-- Combinatorial data of a row. -/
structure RowD (J₀ E₀ St : Type) where
  cla : J₀ → Option (Fin 3)
  ed : E₀ → Option ((J₀ × Option Bool) × (J₀ × Option Bool))
  an : St → Option J₀

variable {J₀ E₀ St : Type}

/-- Requests of a row. -/
abbrev RowQ (E₀ J₀ St : Type) (q L : ℕ) := J₀ ⊕ (E₀ ⊕ (St × (SV q L ⊕ (SL q L ⊕ Unit))))

def labQ (o : Option (Fin 3)) {J : Type} (v : J) : Rq J := match o with | none => .no | some c => .lab c v
def lenQ (o : Option ((J₀ × Option Bool) × (J₀ × Option Bool))) {J' : Type} : Rq (J₀ ⊕ J') := match o with | none => .no | some p => .len (.inl p.1.1) (.inl p.2.1) p.1.2 p.2.2
def strQ (hL : 0 < L) (o : Option J₀) (s : St) (r : SV q L ⊕ (SL q L ⊕ Unit)) : Rq (J₀ ⊕ (St × SV q L)) := match o with
  | none => .no
  | some v => match r with
    | .inl w => .lab (if w = .inl 0 then 2 else 0) (.inr (s, w))
    | .inr (.inl r) => .len (.inr (s, lo r)) (.inr (s, hi r)) none none
    | .inr (.inr _) => .len (.inr (s, lstV hL)) (.inl v) none none

def RowD.f (D : RowD J₀ E₀ St) (hL : 0 < L) : RowQ E₀ J₀ St q L → Rq (J₀ ⊕ (St × SV q L))
  | .inl i => labQ (D.cla i) (.inl i)
  | .inr (.inl e) => lenQ (D.ed e)
  | .inr (.inr (s, r)) => strQ hL (D.an s) s r

/-- Request of the label of a variable. -/
def keyQ : J₀ ⊕ (St × SV q L) → RowQ E₀ J₀ St q L
  | .inl i => .inl i
  | .inr (s, w) => .inr (.inr (s, .inl w))

theorem RowD.f_lab (D : RowD J₀ E₀ St) (hL : 0 < L) {r : RowQ E₀ J₀ St q L} {c v} (h : D.f hL r = .lab c v) : r = keyQ v := by
  rcases r with i | e | ⟨s, r⟩
  · unfold f labQ at h; dsimp only at h
    split at h
    · cases h
    · injection h with _ h; rw [← h]; rfl
  · unfold f lenQ at h; dsimp only at h
    split at h <;> cases h
  · unfold f strQ at h; dsimp only at h
    split at h
    · cases h
    · rcases r with w | r | r <;> dsimp only at h
      · injection h with _ h; rw [← h]; rfl
      · cases h
      · cases h

/-- No fixed labels. -/
theorem RowD.f_fix (D : RowD J₀ E₀ St) (hL : 0 < L) (r : RowQ E₀ J₀ St q L) (v : J₀ ⊕ (St × SV q L)) (σ : Option Bool) (e : ℤ) : D.f hL r ≠ .fix v σ e := fun h => by
  rcases r with i | e | ⟨s, r⟩
  · unfold f labQ at h; dsimp only at h
    split at h <;> cases h
  · unfold f lenQ at h; dsimp only at h
    split at h <;> cases h
  · unfold f strQ at h; dsimp only at h
    split at h
    · cases h
    · rcases r with w | r | r <;> cases h

/-- The three kinds of length requests. -/
theorem RowD.f_len (D : RowD J₀ E₀ St) (hL : 0 < L) {r : RowQ E₀ J₀ St q L} {v v' σ τ} (h : D.f hL r = .len v v' σ τ) :
    (∃ e i j, r = .inr (.inl e) ∧ D.ed e = some ((i, σ), (j, τ)) ∧ v = .inl i ∧ v' = .inl j) ∨ (∃ s t, r = .inr (.inr (s, .inr (.inl t))) ∧ v = .inr (s, lo t) ∧ v' = .inr (s, hi t)) ∨
      ∃ s i, r = .inr (.inr (s, .inr (.inr ()))) ∧ v = .inr (s, lstV hL) ∧ v' = .inl i := by
  rcases r with i | e | ⟨s, r⟩
  · unfold f labQ at h; dsimp only at h
    split at h <;> cases h
  · unfold f lenQ at h; dsimp only at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨⟨i, a⟩, ⟨j, a'⟩⟩ := p
      injection h with h1 h2 h3 h4
      dsimp only at h1 h2 h3 h4; subst h3 h4
      exact .inl ⟨e, i, j, rfl, hp, h1.symm, h2.symm⟩
  · unfold f strQ at h; dsimp only at h
    split at h
    · cases h
    · rename_i i _
      rcases r with w | r | r <;> dsimp only at h
      · cases h
      · injection h with h1 h2; exact .inr (.inl ⟨s, r, rfl, h1.symm, h2.symm⟩)
      · injection h with h1 h2; exact .inr (.inr ⟨s, i, rfl, h1.symm, h2.symm⟩)

/-- **The requests of a row are independent.** -/
theorem RowD.indep (D : RowD J₀ E₀ St) (hL : 0 < L) (hne : ∀ e i j σ τ, D.ed e = some ((i, σ), (j, τ)) → i ≠ j)
    (hinj : ∀ e e' i j σ τ i' j' σ' τ', e ≠ e' → D.ed e = some ((i, σ), (j, τ)) → D.ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) : Rq.Indep (D.f (q := q) hL) where
  lab r r' c c' v h h' := (D.f_lab hL h).trans (D.f_lab hL h').symm
  fix r _ v σ e _ _ h _ := absurd h (D.f_fix hL r v σ e)
  ne r v v' σ τ h := by
    rcases D.f_len hL h with ⟨e, i, j, -, h1, rfl, rfl⟩ | ⟨s, t, -, rfl, rfl⟩ | ⟨s, i, -, rfl, rfl⟩
    · exact fun e' => hne e i j σ τ h1 (Sum.inl.inj e')
    · intro e'
      have := congrArg srk (Prod.mk.inj (Sum.inr.inj e')).2
      rw [srk_hi] at this; omega
    · exact fun e' => by cases e'
  len r r' v w σ τ v' w' σ' τ' hr h h' := by
    rcases D.f_len hL h with ⟨e, i, j, h0, h1, rfl, rfl⟩ | ⟨s, t, h0, rfl, rfl⟩ | ⟨s, i, h0, rfl, rfl⟩ <;> rcases D.f_len hL h' with ⟨e', i', j', h0', h1', rfl, rfl⟩ | ⟨s', t', h0', rfl, rfl⟩ | ⟨s', i', h0', rfl, rfl⟩
    · simp only [Sum.inl.injEq]
      exact hinj e e' i j σ τ i' j' σ' τ' (fun h2 => hr (by rw [h0, h0', h2])) h1 h1'
    · simp
    · simp
    · simp
    · simp only [Sum.inr.injEq, Prod.mk.injEq]
      rintro (⟨⟨h2, h3⟩, -⟩ | ⟨⟨h2, h3⟩, -, h4⟩)
      · exact hr (by rw [h0, h0', h2, lo_inj (congrArg srk h3)])
      · have h5 := congrArg srk h3; have h6 := congrArg srk h4
        rw [srk_hi] at h5 h6; omega
    · simp
    · simp
    · simp
    · simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, or_false]
      rintro ⟨⟨h2, -⟩, -⟩
      exact hr (by rw [h0, h0', h2])

/-! ### Loads -/
variable [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {H : ℕ}

/-- Law of a row. -/
def rowL (C : Law (J₀ → Fin H)) (Y : Law (SV q L → Fin H)) : Law (J₀ ⊕ (St × SV q L) → Fin H) := glue C (glues fun _ => Y)

variable (C : Law (J₀ → Fin H)) (Y : Law (SV q L → Fin H))

theorem rowL_main (Q : (J₀ → Fin H) → Prop) : pr (rowL (St := St) C Y) (fun ω => Q fun j => ω (.inl j)) = pr C Q := pr_glue_left _ _ Q
theorem rowL_str (s : St) (Q : (SV q L → Fin H) → Prop) : pr (rowL (St := St) C Y) (fun ω => Q fun w => ω (.inr (s, w))) = pr Y Q := by
  unfold rowL; rw [pr_glue_right _ _ fun ω : St × SV q L → Fin H => Q fun w => ω (s, w), pr_glues]

theorem sum3 {A B : Type} [Fintype A] [Fintype B] (g : A ⊕ (B ⊕ Unit) → ℝ) : ∑ r, g r = ∑ a, g (.inl a) + (∑ b, g (.inr (.inl b)) + g (.inr (.inr ()))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp

theorem pr_no {J : Type} [Fintype J] [DecidableEq J] (p : Law (J → Fin H)) (z : Fin 4 × Fin H) : pr p (fun ω => (Rq.no : Rq J).slot ω = some z) = 0 := by
  unfold pr; rw [← constant p 0]; exact congrArg _ (funext fun ω => ch_not (by simp [Rq.slot]))
theorem pr_lab {J : Type} [Fintype J] [DecidableEq J] (p : Law (J → Fin H)) (c : Fin 3) (v : J) (z : Fin 4 × Fin H) : pr p (fun ω => (Rq.lab c v).slot ω = some z) = ch (c.castSucc = z.1) * pr p fun ω => ω v = z.2 := by
  unfold pr; rw [← mul]
  refine congrArg _ (funext fun ω => ?_)
  have : ((Rq.lab c v).slot ω = some z) ↔ (c.castSucc = z.1 ∧ ω v = z.2) := by simp only [Rq.slot, Option.some.injEq, Prod.ext_iff]
  simp only [this]
  by_cases h : c.castSucc = z.1
  · simp only [h, true_and, ch_of, one_mul]
  · simp only [h, false_and]; rw [ch_not not_false, zero_mul]
theorem pr_len {J : Type} [Fintype J] [DecidableEq J] (p : Law (J → Fin H)) (i j : J) (σ τ : Option Bool) (z : Fin 4 × Fin H) :
    pr p (fun ω => (Rq.len i j σ τ).slot ω = some z) = ch (z.1 = 3) * pr p fun ω => ln i j σ τ ω = z.2 := by
  unfold pr; rw [← mul]
  refine congrArg _ (funext fun ω => ?_)
  have : ((Rq.len i j σ τ).slot ω = some z) ↔ (z.1 = 3 ∧ ln i j σ τ ω = z.2) := by
    simp only [Rq.slot]
    split_ifs with h
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; exact and_congr_left fun _ => eq_comm
    · simp only [reduceCtorEq, false_iff, not_and]; intro _ e; exact h (e ▸ z.2.2)
  simp only [this]
  by_cases h : z.1 = 3
  · simp only [h, true_and, ch_of, one_mul]
  · simp only [h, false_and]; rw [ch_not not_false, zero_mul]

/-- **Load of a label.** -/
theorem RowD.load_lab (D : RowD J₀ E₀ St) (hL : 0 < L) (c : Fin 3) (x : Fin H) :
    ∑ r, pr (rowL C Y) (fun ω => (D.f (q := q) hL r).slot ω = some (c.castSucc, x)) = ∑ i, ch (D.cla i = some c) * pr C (fun ω => ω i = x) +
      (univ.filter fun s => D.an s ≠ none).card * ((if c = 2 then pr Y fun ω => ω (.inl 0) = x else 0) + if c = 0 then ∑ w, pr Y (fun ω => ω w = x) - pr Y (fun ω => ω (.inl 0) = x) else 0) := by
  have n3 : ¬ (c.castSucc = (3 : Fin 4)) := by fin_cases c <;> decide
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h2 : ∑ e, pr (rowL (St := St) C Y) (fun ω => (D.f (q := q) hL (.inr (.inl e))).slot ω = some (c.castSucc, x)) = 0 := sum_eq_zero fun e _ => by
    show pr _ (fun ω => (lenQ (D.ed e)).slot ω = _) = 0
    rcases D.ed e with _ | p
    · exact pr_no _ _
    · refine (pr_len _ _ _ _ _ _).trans ?_
      rw [ch_not n3, zero_mul]
  rw [h2]
  refine congrArg₂ (· + ·) ?_ ((zero_add _).trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    show pr _ (fun ω => (labQ (D.cla i) _).slot ω = _) = _
    rcases h : D.cla i with _ | c'
    · rw [ch_not (by simp), zero_mul]; exact pr_no _ _
    · refine (pr_lab _ _ _ _).trans ?_
      rw [rowL_main C Y fun ω => ω i = x]
      simp only [Option.some.injEq, (Fin.castSucc_injective 3).eq_iff]
  · rw [Fintype.sum_prod_type, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    show ∑ r, pr _ (fun ω => (strQ hL (D.an s) s r).slot ω = _) = _
    rcases h : D.an s with _ | v
    · rw [if_neg (by simp), Nat.cast_zero, zero_mul]; exact sum_eq_zero fun r _ => pr_no _ _
    · rw [if_pos (by simp), Nat.cast_one, one_mul, sum3]
      have z1 : ∑ r : SL q L, pr (rowL C Y) (fun ω => (strQ hL (some v) s (.inr (.inl r))).slot ω = some (c.castSucc, x)) = 0 := sum_eq_zero fun r _ => (pr_len _ _ _ _ _ _).trans (by rw [ch_not n3, zero_mul])
      have z2 : pr (rowL C Y) (fun ω => (strQ hL (some v) s (.inr (.inr ()) : SV q L ⊕ (SL q L ⊕ Unit))).slot ω = some (c.castSucc, x)) = 0 := (pr_len _ _ _ _ _ _).trans (by rw [ch_not n3, zero_mul])
      rw [z1, z2, add_zero, add_zero]
      clear z1 z2
      have z3 (w : SV q L) : pr (rowL C Y) (fun ω => (strQ hL (some v) s (.inl w)).slot ω = some (c.castSucc, x)) = ch ((if w = .inl 0 then (2 : Fin 3) else 0) = c) * pr Y fun ω => ω w = x := by
        refine (pr_lab _ _ _ _).trans ?_
        rw [rowL_str C Y s fun ω => ω w = x]
        simp only [(Fin.castSucc_injective 3).eq_iff]
      rw [sum_congr rfl fun w _ => z3 w, ← add_sum_erase _ _ (mem_univ (.inl 0 : SV q L)), if_pos rfl]
      have z4 : ∑ w ∈ univ.erase (.inl 0 : SV q L), ch ((if w = .inl 0 then (2 : Fin 3) else 0) = c) * pr Y (fun ω => ω w = x) = ch (0 = c) * (∑ w, pr Y (fun ω => ω w = x) - pr Y fun ω => ω (.inl 0) = x) := by
        rw [← add_sum_erase univ _ (mem_univ (.inl 0 : SV q L)), add_sub_cancel_left, mul_sum]
        exact sum_congr rfl fun w hw => by rw [if_neg (ne_of_mem_erase hw)]
      rw [z4]
      congr 1
      · by_cases h2 : c = 2
        · rw [if_pos h2, ch_of h2.symm, one_mul]
        · rw [if_neg h2, ch_not (Ne.symm h2), zero_mul]
      · by_cases h2 : c = 0
        · rw [if_pos h2, ch_of h2.symm, one_mul]
        · rw [if_neg h2, ch_not (Ne.symm h2), zero_mul]

/-- **Load of a length.** -/
theorem RowD.load_len (D : RowD J₀ E₀ St) (hL : 0 < L) (d : Fin H) :
    ∑ r, pr (rowL C Y) (fun ω => (D.f (q := q) hL r).slot ω = some (3, d)) = ∑ e, (D.ed e).elim 0 (fun p => pr C fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d) +
      ∑ s, (D.an s).elim 0 fun v => ∑ r : SL q L, pr Y (fun ω => ln (lo r) (hi r) none none ω = d) + mean C fun ω => mean Y fun a => ch (((a (lstV hL) : ℤ) - (ω v : ℤ)).natAbs = d) := by
  have c3 (c : Fin 3) : ¬ (c.castSucc = (3 : Fin 4)) := by fin_cases c <;> decide
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i, pr (rowL (St := St) C Y) (fun ω => (D.f (q := q) hL (.inl i)).slot ω = some (3, d)) = 0 := sum_eq_zero fun i _ => by
    show pr _ (fun ω => (labQ (D.cla i) _).slot ω = _) = 0
    rcases D.cla i with _ | c
    · exact pr_no _ _
    · refine (pr_lab _ _ _ _).trans ?_
      rw [ch_not (c3 c), zero_mul]
  rw [h1, zero_add]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    show pr _ (fun ω => (lenQ (D.ed e)).slot ω = _) = _
    rcases D.ed e with _ | p
    · exact pr_no _ _
    · refine (pr_len _ _ _ _ _ _).trans ?_
      rw [ch_of rfl, one_mul]
      exact rowL_main C Y fun ω => ln p.1.1 p.2.1 p.1.2 p.2.2 ω = d
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    show ∑ r, pr _ (fun ω => (strQ hL (D.an s) s r).slot ω = _) = _
    rcases D.an s with _ | v
    · exact sum_eq_zero fun r _ => pr_no _ _
    · rw [sum3]
      have z1 : ∑ w : SV q L, pr (rowL C Y) (fun ω => (strQ hL (some v) s (.inl w)).slot ω = some (3, d)) = 0 := sum_eq_zero fun w _ => (pr_lab _ _ _ _).trans (by rw [ch_not (c3 _), zero_mul])
      rw [z1, zero_add]
      show _ = ∑ r : SL q L, pr Y (fun ω => ln (lo r) (hi r) none none ω = d) + _
      congr 1
      · refine sum_congr rfl fun r _ => (pr_len _ _ _ _ _ _).trans ?_
        rw [ch_of rfl, one_mul]
        exact rowL_str C Y s fun ω => ln (lo r) (hi r) none none ω = d
      · refine (pr_len _ _ _ _ _ _).trans ?_
        rw [ch_of rfl, one_mul]
        have h2 : (fun ω : J₀ ⊕ (St × SV q L) → Fin H => ch (ln (.inr (s, lstV hL)) (.inl v) none none ω = d)) = fun ω => (fun x y : Fin H => ch (((y : ℤ) - (x : ℤ)).natAbs = d)) (ω (.inl v)) (ω (.inr (s, lstV hL))) := rfl
        unfold pr
        rw [h2]
        unfold rowL
        rw [mean_glue_lr C (glues fun _ : St => Y) v (s, lstV hL) fun x y : Fin H => ch (((y : ℤ) - (x : ℤ)).natAbs = d)]
        refine congrArg _ (funext fun ω => ?_)
        exact pr_glues (fun _ : St => Y) s fun a => ((a (lstV hL) : ℤ) - (ω v : ℤ)).natAbs = d

end LargeTrees.LongChains
