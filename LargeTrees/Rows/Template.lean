import Graceful.Robust

/-!
# A reserve graph with bounded degrees

Dumas's `reserve_graph` bounds only the total degree. `split` replaces every vertex on either side by a
chain, so lists and degrees are at most 3. A vertex `w` gets objects `c (i, w)`, one per incidence, and
slots that absorb all but one of `w, c (i, w)`. A slot `i` gets objects `x (i, w)` and slots that absorb
exactly one `c (i, w)`.
-/

noncomputable section

namespace LargeTrees.Rows.Template
open Finset

section next
variable {α : Type} [LinearOrder α]

/-- The next element of `A` after `a`. -/
def nx (A : Finset α) (a : α) : Option α :=
  if h : (A.filter fun b => a < b).Nonempty then some ((A.filter fun b => a < b).min' h) else none

theorem nx_some {A : Finset α} {a b : α} (h : nx A a = some b) : b ∈ A ∧ a < b ∧ ∀ c ∈ A, a < c → b ≤ c := by
  unfold nx at h
  split at h
  next hn =>
    obtain rfl := Option.some.inj h
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hn)
    exact ⟨h1, h2, fun c hc hac => min'_le _ _ (mem_filter.2 ⟨hc, hac⟩)⟩
  next => cases h

theorem nx_none {A : Finset α} {a c : α} (h : nx A a = none) (hc : c ∈ A) : c ≤ a := by
  unfold nx at h
  split at h
  next => cases h
  next hn => exact not_lt.1 fun hac => hn ⟨c, mem_filter.2 ⟨hc, hac⟩⟩

theorem nx_inj {A : Finset α} {a a' : α} (ha : a ∈ A) (ha' : a' ∈ A) (h : nx A a = nx A a') : a = a' := by
  have key : ∀ a ∈ A, ∀ a' ∈ A, nx A a = nx A a' → ¬ a < a' := by
    intro a _ a' ha' h hlt
    cases hb : nx A a with
    | none => exact absurd (nx_none hb ha') (not_le.2 hlt)
    | some b => exact absurd ((nx_some hb).2.2 a' ha' hlt) (not_le.2 (nx_some (h ▸ hb)).2.1)
  exact le_antisymm (not_lt.1 (key a' ha' a ha h.symm)) (not_lt.1 (key a ha a' ha' h))
end next

variable {n k : ℕ}

abbrev Slot (n k : ℕ) := (Fin n × Fin k) ⊕ (Fin n × Fin k) ⊕ Fin n
abbrev Ob (n k : ℕ) := Fin k ⊕ (Fin n × Fin k) ⊕ (Fin n × Fin k)

def cc (i : Fin n) (w : Fin k) : Ob n k := .inr (.inl (i, w))
def xx (i : Fin n) (w : Fin k) : Ob n k := .inr (.inr (i, w))

variable (t : Fin n → Finset (Fin k))

/-- Slots whose list contains `w`. -/
def nb (w : Fin k) : Finset (Fin n) := univ.filter fun i => w ∈ t i

/-- The object after `c (i, w)` in the chain of `w`. -/
def wn (i : Fin n) (w : Fin k) : Ob n k := (nx (nb t w) i).elim (.inl w) fun j => cc j w

/-- Incidences. -/
def inc : Finset (Fin n × Fin k) := univ.filter fun e => e.2 ∈ t e.1

def slots : Finset (Slot n k) := (inc t).disjSum ((inc t).disjSum univ)
def obs : Finset (Ob n k) := univ.disjSum ((inc t).disjSum (inc t))

def lst : Slot n k → Finset (Ob n k)
  | .inl (i, w) => {cc i w, wn t i w}
  | .inr (.inl (i, w)) => {cc i w, xx i w, (nx (t i) w).elim (xx i w) (xx i)}
  | .inr (.inr i) => ((t i).filter fun w => ∀ w' ∈ t i, w ≤ w').image (xx i)

theorem lst_card (s : Slot n k) : (lst t s).card ≤ 3 := by
  rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
  · exact card_le_two.trans (by norm_num)
  · exact card_le_three
  · refine card_image_le.trans ((card_le_one.2 fun a ha b hb => ?_).trans (by norm_num))
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    obtain ⟨h3, h4⟩ := mem_filter.1 hb
    exact le_antisymm (h2 b h3) (h4 a h1)

theorem wn_cc {i j : Fin n} {w v : Fin k} (h : wn t i w = cc j v) : w = v ∧ nx (nb t w) i = some j := by
  unfold wn at h
  cases hx : nx (nb t w) i with
  | none => rw [hx] at h; cases h
  | some l => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩

theorem wn_inl {i : Fin n} {w v : Fin k} (h : wn t i w = .inl v) : w = v ∧ nx (nb t w) i = none := by
  unfold wn at h
  cases hx : nx (nb t w) i with
  | none => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩
  | some l => rw [hx] at h; cases h

theorem wn_xx {i j : Fin n} {w v : Fin k} : wn t i w ≠ xx j v := by
  intro h
  unfold wn at h
  cases hx : nx (nb t w) i with
  | none => rw [hx] at h; cases h
  | some l => rw [hx] at h; cases h

/-- Three classes with at most one member each. -/
theorem card_le_of_classes {β : Type} [DecidableEq β] {F : Finset β} {A B C : β → Prop} (h : ∀ s ∈ F, A s ∨ B s ∨ C s)
    (hA : ∀ s ∈ F, ∀ s' ∈ F, A s → A s' → s = s') (hB : ∀ s ∈ F, ∀ s' ∈ F, B s → B s' → s = s')
    (hC : ∀ s ∈ F, ∀ s' ∈ F, C s → C s' → s = s') : F.card ≤ 3 := by
  classical
  have h1 (D : β → Prop) (hD : ∀ s ∈ F, ∀ s' ∈ F, D s → D s' → s = s') : (F.filter D).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => hD a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 ha).2 (mem_filter.1 hb).2
  have h2 : F ⊆ F.filter A ∪ (F.filter B ∪ F.filter C) := fun s hs => by
    simp only [mem_union, mem_filter, hs, true_and]
    exact h s hs
  have h3 := card_le_card h2
  have h4 := card_union_le (F.filter A) (F.filter B ∪ F.filter C)
  have h5 := card_union_le (F.filter B) (F.filter C)
  have := h1 A hA; have := h1 B hB; have := h1 C hC
  omega

theorem elim_xx {i j : Fin n} {w u : Fin k} (h : (nx (t i) w).elim (xx i w) (xx i) = (xx j u : Ob n k)) :
    i = j ∧ (w = u ∨ nx (t i) w = some u) := by
  cases hx : nx (t i) w with
  | none => rw [hx] at h; cases h; exact ⟨rfl, .inl rfl⟩
  | some l => rw [hx] at h; cases h; exact ⟨rfl, .inr rfl⟩

theorem elim_ne {i : Fin n} {w : Fin k} {v : Ob n k} (hv : ∀ j u, v ≠ xx j u) :
    v ≠ (nx (t i) w).elim (xx i w) (xx i) := by
  cases nx (t i) w with
  | none => exact hv _ _
  | some l => exact hv _ _

theorem mem_inc {i : Fin n} {w : Fin k} : (i, w) ∈ inc t ↔ w ∈ t i := by simp [inc]
theorem mem_nb {i : Fin n} {w : Fin k} : i ∈ nb t w ↔ w ∈ t i := by simp [nb]
theorem mem_slots_l {e : Fin n × Fin k} : (.inl e : Slot n k) ∈ slots t ↔ e ∈ inc t := by simp [slots]
theorem mem_slots_m {e : Fin n × Fin k} : (.inr (.inl e) : Slot n k) ∈ slots t ↔ e ∈ inc t := by simp [slots]
/-- Every object is in at most three lists. -/
theorem deg_le (v : Ob n k) : ((slots t).filter fun s => v ∈ lst t s).card ≤ 3 := by
  rcases v with u | ⟨j, u⟩ | ⟨j, u⟩
  · refine (card_le_one.2 fun s hs s' hs' => ?_).trans (by norm_num)
    have key : ∀ s ∈ (slots t).filter fun s => (.inl u : Ob n k) ∈ lst t s, ∃ i, s = .inl (i, u) ∧ i ∈ nb t u ∧
        nx (nb t u) i = none := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2
        · cases h2
        · obtain ⟨rfl, h3⟩ := wn_inl t h2.symm
          exact ⟨i, rfl, (mem_nb t).2 ((mem_inc t).1 ((mem_slots_l t).1 h1)), h3⟩
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        · cases h2
        · cases h2
        · exact absurd h2 (elim_ne t fun _ _ h => by cases h)
      · obtain ⟨_, _, h3⟩ := mem_image.1 h2
        cases h3
    obtain ⟨i, rfl, h1, h2⟩ := key s hs
    obtain ⟨i', rfl, h3, h4⟩ := key s' hs'
    rw [nx_inj h1 h3 (h2.trans h4.symm)]
  · refine card_le_of_classes (A:=fun s => s = .inl (j, u)) (B:=fun s => s = .inr (.inl (j, u)))
      (C:=fun s => ∃ i, s = .inl (i, u) ∧ i ∈ nb t u ∧ nx (nb t u) i = some j) (fun s hs => ?_)
      (fun s _ s' _ h h' => h.trans h'.symm) (fun s _ s' _ h h' => h.trans h'.symm) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2
        · cases h2; exact .inl rfl
        · obtain ⟨rfl, h3⟩ := wn_cc t h2.symm
          exact .inr (.inr ⟨i, rfl, (mem_nb t).2 ((mem_inc t).1 ((mem_slots_l t).1 h1)), h3⟩)
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        · cases h2; exact .inr (.inl rfl)
        · cases h2
        · exact absurd h2 (elim_ne t fun _ _ h => by cases h)
      · obtain ⟨_, _, h3⟩ := mem_image.1 h2
        cases h3
    · rintro s _ s' _ ⟨i, rfl, h1, h2⟩ ⟨i', rfl, h3, h4⟩
      rw [nx_inj h1 h3 (h2.trans h4.symm)]
  · refine card_le_of_classes (A:=fun s => s = .inr (.inr j)) (B:=fun s => s = .inr (.inl (j, u)))
      (C:=fun s => ∃ w, s = .inr (.inl (j, w)) ∧ w ∈ t j ∧ nx (t j) w = some u) (fun s hs => ?_)
      (fun s _ s' _ h h' => h.trans h'.symm) (fun s _ s' _ h h' => h.trans h'.symm) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2
        · cases h2
        · exact absurd h2.symm (wn_xx t)
      · simp only [lst, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        · cases h2
        · cases h2; exact .inr (.inl rfl)
        · obtain ⟨rfl, rfl | h3⟩ := elim_xx t h2.symm
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨w, rfl, (mem_inc t).1 ((mem_slots_m t).1 h1), h3⟩)
      · obtain ⟨_, _, h3⟩ := mem_image.1 h2
        cases h3
        exact .inl rfl
    · rintro s _ s' _ ⟨i, rfl, h1, h2⟩ ⟨i', rfl, h3, h4⟩
      rw [nx_inj h1 h3 (h2.trans h4.symm)]
/-- The matching given by a system of representatives `g` of the old lists. -/
def mt (g : Fin n → Fin k) : Slot n k → Ob n k
  | .inl (i, w) => if ∃ j ≤ i, g j = w then wn t i w else cc i w
  | .inr (.inl (i, w)) => if w = g i then cc i w else if g i < w then xx i w else (nx (t i) w).elim (xx i w) (xx i)
  | .inr (.inr i) => if h : (t i).Nonempty then xx i ((t i).min' h) else xx i (g i)

/-- Value of `mt` on a slot of the second kind that is not the chosen one. -/
theorem mt_mid {g : Fin n → Fin k} (hgt : ∀ i, g i ∈ t i) {i : Fin n} {w : Fin k} (hw : w ≠ g i) :
    ∃ u ∈ t i ∪ {w}, mt t g (.inr (.inl (i, w))) = xx i u ∧
      ((g i < w ∧ u = w) ∨ (w < u ∧ u ≤ g i ∧ nx (t i) w = some u)) := by
  simp only [mt, if_neg hw]
  by_cases h : g i < w
  · exact ⟨w, by simp, if_pos h, .inl ⟨h, rfl⟩⟩
  · rw [if_neg h]
    have h1 : w < g i := lt_of_le_of_ne (not_lt.1 h) hw
    cases hx : nx (t i) w with
    | none => exact absurd (nx_none hx (hgt i)) (not_le.2 h1)
    | some u =>
      obtain ⟨h2, h3, h4⟩ := nx_some hx
      exact ⟨u, mem_union_left _ h2, rfl, .inr ⟨h3, h4 _ (hgt i) h1, rfl⟩⟩

theorem mt_left {g : Fin n → Fin k} {i : Fin n} {w : Fin k} (_ : w ∈ t i) :
    ((∃ j ≤ i, g j = w) ∧ ((mt t g (.inl (i, w)) = .inl w ∧ nx (nb t w) i = none) ∨
      ∃ l, mt t g (.inl (i, w)) = cc l w ∧ nx (nb t w) i = some l ∧ i < l ∧ w ∈ t l)) ∨
    ((¬ ∃ j ≤ i, g j = w) ∧ mt t g (.inl (i, w)) = cc i w) := by
  by_cases h : ∃ j ≤ i, g j = w
  · refine .inl ⟨h, ?_⟩
    simp only [mt, if_pos h]
    unfold wn
    cases hx : nx (nb t w) i with
    | none => exact .inl ⟨rfl, rfl⟩
    | some l =>
      obtain ⟨h1, h2, _⟩ := nx_some hx
      exact .inr ⟨l, rfl, rfl, h2, (mem_nb t).1 h1⟩
  · exact .inr ⟨h, if_neg h⟩

theorem split {g : Fin n → Fin k} (hg : Function.Injective g) (hgt : ∀ i, g i ∈ t i) :
    Set.InjOn (mt t g) (slots t) ∧ (∀ s ∈ slots t, mt t g s ∈ lst t s) ∧
      (slots t).image (mt t g) = obs t \ ((univ \ univ.image g).image .inl) := by
  have hr (i) : mt t g (.inr (.inr i)) = xx i ((t i).min' ⟨_, hgt i⟩) := dif_pos _
  have hi : Set.InjOn (mt t g) (slots t) := by
    -- a slot of the first kind never collides with one of the second or third
    have h12 (i w i' w') (hw : w ∈ t i) (h : mt t g (.inl (i, w)) = mt t g (.inr (.inl (i', w')))) : False := by
      by_cases hw' : w' = g i'
      · have e : mt t g (.inr (.inl (i', w'))) = cc i' w' := if_pos hw'
        rw [e] at h
        rcases mt_left t hw with ⟨⟨j, hj, hj'⟩, ⟨h1, _⟩ | ⟨l, h1, _, h2, _⟩⟩ | ⟨h1, h2⟩
        · rw [h1] at h; cases h
        · rw [h1] at h; cases h
          have := hg (hj'.trans hw')
          omega
        · rw [h2] at h; cases h
          exact h1 ⟨i, le_rfl, hw'.symm⟩
      · obtain ⟨u, _, e, _⟩ := mt_mid t hgt hw'
        rw [e] at h
        rcases mt_left t hw with ⟨_, ⟨h1, _⟩ | ⟨l, h1, _⟩⟩ | ⟨_, h1⟩ <;> rw [h1] at h <;> cases h
    have h13 (i w i') (hw : w ∈ t i) (h : mt t g (.inl (i, w)) = mt t g (.inr (.inr i'))) : False := by
      rw [hr] at h
      rcases mt_left t hw with ⟨_, ⟨h1, _⟩ | ⟨l, h1, _⟩⟩ | ⟨_, h1⟩ <;> rw [h1] at h <;> cases h
    have h23 (i w i') (hw : w ∈ t i) (h : mt t g (.inr (.inl (i, w))) = mt t g (.inr (.inr i'))) : False := by
      rw [hr] at h
      by_cases hw' : w = g i
      · have e : mt t g (.inr (.inl (i, w))) = cc i w := if_pos hw'
        rw [e] at h; cases h
      · obtain ⟨u, _, e, h1⟩ := mt_mid t hgt hw'
        rw [e] at h; cases h
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact absurd (min'_le _ _ (hgt i)) (not_le.2 (h2 ▸ h1))
        · exact absurd (min'_le _ _ hw) (not_le.2 h1)
    rintro (⟨i, w⟩ | ⟨i, w⟩ | i) hs (⟨i', w'⟩ | ⟨i', w'⟩ | i') hs' h
    · have hw := (mem_inc t).1 ((mem_slots_l t).1 hs)
      have hw' := (mem_inc t).1 ((mem_slots_l t).1 hs')
      rcases mt_left t hw with ⟨⟨j, hj, hj'⟩, ⟨h1, h2⟩ | ⟨l, h1, h2, h3, _⟩⟩ | ⟨h1, h2⟩ <;>
        rcases mt_left t hw' with ⟨⟨j', hk, hk'⟩, ⟨h1', h2'⟩ | ⟨l', h1', h2', h3', _⟩⟩ | ⟨h1', h2'⟩
      · rw [h1, h1'] at h; cases h
        rw [nx_inj ((mem_nb t).2 hw) ((mem_nb t).2 hw') (h2.trans h2'.symm)]
      · rw [h1, h1'] at h; cases h
      · rw [h1, h2'] at h; cases h
      · rw [h1, h1'] at h; cases h
      · rw [h1, h1'] at h; cases h
        rw [nx_inj ((mem_nb t).2 hw) ((mem_nb t).2 hw') (h2.trans h2'.symm)]
      · rw [h1, h2'] at h; cases h
        exact absurd ⟨j, hj.trans h3.le, hj'⟩ h1'
      · rw [h2, h1'] at h; cases h
      · rw [h2, h1'] at h; cases h
        exact absurd ⟨j', hk.trans h3'.le, hk'⟩ h1
      · rw [h2, h2'] at h; cases h; rfl
    · exact (h12 i w i' w' ((mem_inc t).1 ((mem_slots_l t).1 hs)) h).elim
    · exact (h13 i w i' ((mem_inc t).1 ((mem_slots_l t).1 hs)) h).elim
    · exact (h12 i' w' i w ((mem_inc t).1 ((mem_slots_l t).1 hs')) h.symm).elim
    · have hw := (mem_inc t).1 ((mem_slots_m t).1 hs)
      have hw' := (mem_inc t).1 ((mem_slots_m t).1 hs')
      by_cases h1 : w = g i <;> by_cases h1' : w' = g i'
      · rw [show mt t g (.inr (.inl (i, w))) = cc i w from if_pos h1,
          show mt t g (.inr (.inl (i', w'))) = cc i' w' from if_pos h1'] at h
        cases h; rfl
      · obtain ⟨u, _, e, _⟩ := mt_mid t hgt h1'
        rw [show mt t g (.inr (.inl (i, w))) = cc i w from if_pos h1, e] at h
        cases h
      · obtain ⟨u, _, e, _⟩ := mt_mid t hgt h1
        rw [show mt t g (.inr (.inl (i', w'))) = cc i' w' from if_pos h1', e] at h
        cases h
      · obtain ⟨u, _, e, h2⟩ := mt_mid t hgt h1
        obtain ⟨u', _, e', h2'⟩ := mt_mid t hgt h1'
        rw [e, e'] at h
        cases h
        rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ <;> rcases h2' with ⟨h2', h3'⟩ | ⟨h2', h3', h4'⟩
        · rw [← h3, ← h3']
        · exact absurd (h3 ▸ h2) (not_lt.2 h3')
        · exact absurd (h3' ▸ h2') (not_lt.2 h3)
        · rw [nx_inj hw hw' (h4.trans h4'.symm)]
    · exact (h23 i w i' ((mem_inc t).1 ((mem_slots_m t).1 hs)) h).elim
    · exact (h13 i' w' i ((mem_inc t).1 ((mem_slots_l t).1 hs')) h.symm).elim
    · exact (h23 i' w' i ((mem_inc t).1 ((mem_slots_m t).1 hs')) h.symm).elim
    · rw [hr, hr] at h
      cases h; rfl
  have hl : ∀ s ∈ slots t, mt t g s ∈ lst t s := by
    rintro (⟨i, w⟩ | ⟨i, w⟩ | i) hs
    · simp only [mt, lst, mem_insert, mem_singleton]
      split
      · exact .inr rfl
      · exact .inl rfl
    · simp only [mt, lst, mem_insert, mem_singleton]
      split
      · exact .inl rfl
      · split
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · rw [hr]
      exact mem_image_of_mem _ (mem_filter.2 ⟨min'_mem _ _, fun w' hw' => min'_le _ _ hw'⟩)
  refine ⟨hi, hl, eq_of_subset_of_card_le (fun v hv => ?_) ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
    have o1 (w : Fin k) : (.inl w : Ob n k) ∈ obs t := by simp [obs]
    have o2 {i : Fin n} {w : Fin k} (h : w ∈ t i) : cc i w ∈ obs t := by simp [obs, cc, inc, h]
    have o3 {i : Fin n} {w : Fin k} (h : w ∈ t i) : xx i w ∈ obs t := by simp [obs, xx, inc, h]
    have nr (e) : (.inr e : Ob n k) ∉ (univ \ univ.image g).image .inl := fun h => by
      obtain ⟨_, _, h⟩ := mem_image.1 h; cases h
    rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
    · have hw := (mem_inc t).1 ((mem_slots_l t).1 hs)
      rcases mt_left t (g:=g) hw with ⟨⟨j, _, hj⟩, ⟨h1, _⟩ | ⟨l, h1, _, _, h2⟩⟩ | ⟨_, h1⟩ <;> rw [h1]
      · refine mem_sdiff.2 ⟨o1 w, fun h => ?_⟩
        obtain ⟨w', h2, h3⟩ := mem_image.1 h
        cases h3
        exact (mem_sdiff.1 h2).2 (mem_image.2 ⟨j, mem_univ _, hj⟩)
      · exact mem_sdiff.2 ⟨o2 h2, nr _⟩
      · exact mem_sdiff.2 ⟨o2 hw, nr _⟩
    · have hw := (mem_inc t).1 ((mem_slots_m t).1 hs)
      by_cases h1 : w = g i
      · rw [show mt t g (.inr (.inl (i, w))) = cc i w from if_pos h1]
        exact mem_sdiff.2 ⟨o2 hw, nr _⟩
      · obtain ⟨u, hu, e, _⟩ := mt_mid t hgt h1
        rw [e]
        refine mem_sdiff.2 ⟨o3 ?_, nr _⟩
        rcases mem_union.1 hu with hu | hu
        · exact hu
        · rwa [mem_singleton.1 hu]
    · rw [hr]
      exact mem_sdiff.2 ⟨o3 (min'_mem _ _), nr _⟩
  · rw [card_image_of_injOn hi, card_sdiff (fun v hv => by
        obtain ⟨w, _, rfl⟩ := mem_image.1 hv; simp [obs]), card_image_of_injective _ Sum.inl_injective,
      card_sdiff (subset_univ _), card_image_of_injective _ hg]
    simp only [obs, slots, card_disjSum, card_univ, Fintype.card_fin]
    omega

theorem lst_sub (s : Slot n k) (hs : s ∈ slots t) : lst t s ⊆ obs t := by
  have o1 (w : Fin k) : (.inl w : Ob n k) ∈ obs t := by simp [obs]
  have o2 {i : Fin n} {w : Fin k} (h : w ∈ t i) : cc i w ∈ obs t := by simp [obs, cc, inc, h]
  have o3 {i : Fin n} {w : Fin k} (h : w ∈ t i) : xx i w ∈ obs t := by simp [obs, xx, inc, h]
  rcases s with ⟨i, w⟩ | ⟨i, w⟩ | i
  · have hw := (mem_inc t).1 ((mem_slots_l t).1 hs)
    simp only [lst, insert_subset_iff, singleton_subset_iff]
    refine ⟨o2 hw, ?_⟩
    unfold wn
    cases hx : nx (nb t w) i with
    | none => exact o1 w
    | some l => exact o2 ((mem_nb t).1 (nx_some hx).1)
  · have hw := (mem_inc t).1 ((mem_slots_m t).1 hs)
    simp only [lst, insert_subset_iff, singleton_subset_iff]
    refine ⟨o2 hw, o3 hw, ?_⟩
    cases hx : nx (t i) w with
    | none => exact o3 hw
    | some l => exact o3 (nx_some hx).1
  · exact image_subset_iff.2 fun w hw => o3 (mem_filter.1 hw).1
/-- **Reserve graph with lists and degrees at most three.** The last `q` of the `r+q` old objects are
flexible: any `h` of them can be left out. -/
theorem template {r q h : ℕ} (hr : 2*q ≤ r) (hq : 1 ≤ q) (hh : 2*h ≤ q) :
    ∃ (n : ℕ) (S : Finset (Slot n (r+q))) (Ω : Finset (Ob n (r+q))) (t : Slot n (r+q) → Finset (Ob n (r+q))),
      S.card ≤ 193*(r+q) ∧ Ω.card ≤ 193*(r+q) ∧ (∀ w, .inl w ∈ Ω) ∧ (∀ s, (t s).card ≤ 3) ∧ (∀ s ∈ S, t s ⊆ Ω) ∧
      (∀ v, (S.filter fun s => v ∈ t s).card ≤ 3) ∧ ∀ B : Finset (Fin (r+q)), (∀ b ∈ B, r ≤ b.val) → B.card = h →
        ∃ f : Slot n (r+q) → Ob n (r+q), Set.InjOn f S ∧ (∀ s ∈ S, f s ∈ t s) ∧ S.image f = Ω \ B.image .inl := by
  let R : Finset (Fin (r+q)) := univ.filter fun i => i.val < r
  let Q : Finset (Fin (r+q)) := univ.filter fun i => r ≤ i.val
  have hR : R.card = r := by
    have : R = univ.map (Fin.castAddEmb q) := by
      ext i
      simp only [R, mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hd : Disjoint R Q := disjoint_left.2 fun i h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hu : R ∪ Q = univ := by
    ext i; simp only [R, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hQ : Q.card = q := by
    have h1 := card_union_of_disjoint hd
    rw [hu, card_univ, Fintype.card_fin, hR] at h1
    omega
  obtain ⟨t, h1, h2⟩ := RandomTree.Reserve.reserve_graph R Q h hu hd (by omega) (by omega) (by omega)
  have hn : R.card + Q.card - h ≤ r + q := by omega
  generalize R.card + Q.card - h = n at t h1 h2 hn
  have hi : (inc t).card ≤ 96*n := by
    refine le_trans (le_of_eq ?_) h1
    unfold inc
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    exact congrArg card (by ext w; simp)
  refine ⟨n, slots t, obs t, lst t, ?_, ?_, fun w => by simp [obs], lst_card t, lst_sub t, deg_le t, fun B hB hc => ?_⟩
  · simp only [slots, card_disjSum, card_univ, Fintype.card_fin]; omega
  · simp only [obs, card_disjSum, card_univ, Fintype.card_fin]; omega
  · obtain ⟨g, hg, hgt, hgi⟩ := h2 B (fun b hb => mem_filter.2 ⟨mem_univ _, hB b hb⟩) hc
    obtain ⟨h3, h4, h5⟩ := split t hg hgt
    refine ⟨mt t g, h3, h4, ?_⟩
    rw [h5, hgi, sdiff_sdiff_eq_self (subset_univ B)]

end LargeTrees.Rows.Template
