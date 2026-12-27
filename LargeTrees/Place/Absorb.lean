import LargeTrees.Rows.Edit

/-!
# Absorbing extra labels (`finish.tex`: "Assign every extra label in `P \ P₀` to a fresh middle `A`")

`absorb`: the extra unused labels may be anywhere, also near the ends. Each is matched by a row with a
parent label and a length of the original colours, both at depth at least `κ m`. The remaining edits
satisfy the hypotheses of Lemma `rows`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset LargeTrees.Rows
open scoped Classical

variable {m J : ℕ} {ρ κ c : ℝ} {X : Fin 3 → Finset ℕ} {G : Finset (Nm m)}

/-- The numbers of a row. -/
def trip (a y d : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => y
  | 2 => d

theorem mem_trip {a y d x : ℕ} (ha : a ≤ m) (hy : y ≤ m) (hd : d ≤ m) (hx : x ≤ m) (i : Fin 3) :
    (ob i x : Nm m) ∈ tri (ob 0 a, ob 1 y, ob 2 d) ↔ x = trip a y d i := by
  have ht : ∀ j, trip a y d j ≤ m := fun j => by fin_cases j <;> assumption
  have h : ∀ s : Nm m, s ∈ tri (ob 0 a, ob 1 y, ob 2 d) ↔ ∃ j, s = ob j (trip a y d j) := fun s => by
    simp only [tri, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    · rintro ⟨j, h⟩
      fin_cases j
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  rw [h]
  constructor
  · rintro ⟨j, hj⟩
    have h1 := ob_part hj
    subst h1
    exact ob_inj hx (ht i) hj
  · rintro rfl; exact ⟨i, rfl⟩

theorem del_trip (hX : ∀ i, ∀ x ∈ X i, x ≤ m) {a y d : ℕ} (ha : a ≤ m) (hy : y ≤ m) (hd : d ≤ m)
    (i : Fin 3) : del m X (tri (ob 0 a, ob 1 y, ob 2 d)) i = (X i).erase (trip a y d i) := by
  ext x
  simp only [del, mem_filter, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 ((mem_trip ha hy hd (hX i x h1) i).2 h), h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 ((mem_trip ha hy hd (hX i x h2) i).1 h)⟩

/-- Removing a row. -/
theorem of_del {a y d : ℕ} (ha : a ∈ X 0) (hy : y ∈ X 1) (hd : d ∈ X 2) (ha' : a ≤ m) (hy' : y ≤ m)
    (hr : gap a y = d)
    (h : (objs m (del m X (tri (ob 0 a, ob 1 y, ob 2 d)))).val ∈ (num m).T) :
    (objs m X).val ∈ (num m).T := by
  have hdm : d ≤ m := by unfold gap at hr; omega
  have hsub : tri (ob 0 a, ob 1 y, ob 2 d) ⊆ objs m X := by
    intro s hs
    simp only [tri, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [(mem_objs ha').2 ha, (mem_objs hy').2 hy, (mem_objs hdm).2 hd]
  have hrow := isRow_ob ha' hy' hr
  rw [objs_del] at h
  rw [← val_sdiff hsub]
  exact AddSubmonoid.add_mem _ h (hrow.val.1 ▸ hrow.mem)

/-- Edits with `n` extra labels anywhere; all other edits are counted by depth. -/
structure Rough (m J : ℕ) (ρ κ : ℝ) (n : ℕ) (X : Fin 3 → Finset ℕ) (G : Finset (Nm m)) : Prop where
  lab : ∀ i, i ≠ 2 → ∀ x ∈ X i, 1 ≤ x ∧ x ≤ m
  len : ∀ d ∈ X 2, 1 ≤ d ∧ d + J ≤ m
  size : ∀ i, (X i).card = (X 0).card
  even : (∑ i, ∑ x ∈ X i, x) % 2 = 0
  extra : ((X 1).filter fun y => (ob 1 y : Nm m) ∉ G).card ≤ n
  few : ∀ k, J ≤ k → k ≤ m →
    (((symmDiff (objs m X) G).filter fun v => dp v ≤ k ∧ ¬(v.1 = 1 ∧ v ∉ G)).card : ℝ) +
      (if κ*m ≤ k then 2*(n:ℝ) else 0) ≤ ρ*k

theorem dp_label {i : Fin 3} (hi : i ≠ 2) {x : ℕ} (hx : x ≤ m) :
    dp (ob i x : Nm m) = min x (m - x) := by
  have : (ob i x : Nm m).1 ≠ 2 := hi
  rw [dp, if_neg this, ob_val hx]

theorem dp_length {d : ℕ} (hd : d ≤ m) : dp (ob 2 d : Nm m) = m - d := by
  rw [dp, if_pos (show (ob 2 d : Nm m).1 = 2 from rfl), ob_val hd]

theorem absorb (hc : 0 < c) (hc1 : c ≤ 4/5) (hρ : 8*ρ ≤ c) (hκ : 8*κ = c) (hm : 12 ≤ c*m) (hJ : J ≤ m)
    (hrow : ∀ X, Edits m J ρ X G → (objs m X).val ∈ (num m).T)
    (hl : ∀ y, 1 ≤ y → y ≤ m → c*m ≤ ((((range (m+1)).filter fun a =>
      1 ≤ gap y a ∧ 10*gap y a ≤ 9*m).filter fun a =>
        ({ob 0 a, ob 2 (gap y a)} : Finset (Nm m)) ⊆ G).card : ℝ)) :
    ∀ n X, Rough m J ρ κ n X G → (objs m X).val ∈ (num m).T := by
  intro n
  induction n with
  | zero =>
    intro X h
    refine hrow X ⟨h.lab, h.len, h.size, h.even, fun k h1 h2 => ?_⟩
    have h3 := h.few k h1 h2
    have h4 : (0:ℝ) ≤ if κ*m ≤ k then 2*((0:ℕ):ℝ) else 0 := by split <;> simp
    refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (by linarith only [h3, h4])
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    refine mem_filter.2 ⟨hv1, hv2, ?_⟩
    rintro ⟨h5, h6⟩
    have h7 : v ∈ objs m X := by
      rcases mem_symmDiff.1 hv1 with h | h
      exacts [h.1, absurd h.1 h6]
    have h8 : v.2.val ∈ (X 1).filter fun y => (ob 1 y : Nm m) ∉ G :=
      mem_filter.2 ⟨h5 ▸ (mem_filter.1 h7).2, by rw [← h5, ob_eta]; exact h6⟩
    have := card_pos.2 ⟨_, h8⟩
    have := h.extra
    omega
  | succ n ih =>
    intro X h
    by_cases he : ((X 1).filter fun y => (ob 1 y : Nm m) ∉ G) = ∅
    · refine ih X ⟨h.lab, h.len, h.size, h.even, by rw [he]; simp, fun k h1 h2 => ?_⟩
      refine le_trans (add_le_add_left ?_ _) (h.few k h1 h2)
      split
      · push_cast; linarith only []
      · exact le_rfl
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 he
    obtain ⟨hyX, hyG⟩ := mem_filter.1 hy
    obtain ⟨y1, y2⟩ := h.lab 1 (by decide) y hyX
    have hle : ∀ i, ∀ x ∈ X i, x ≤ m := fun i x hx => by
      by_cases hi : i = 2
      · subst hi; have := h.len x hx; omega
      · exact (h.lab i hi x hx).2
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hκ1 : κ ≤ 1/10 := by linarith only [hκ, hc1]
    -- edited objects other than extra labels
    let E := (symmDiff (objs m X) G).filter fun v => dp v ≤ m ∧ ¬(v.1 = 1 ∧ v ∉ G)
    have hE : (E.card : ℝ) ≤ ρ*m := by
      have h1 := h.few m hJ le_rfl
      have h2 : (0:ℝ) ≤ if κ*m ≤ m then 2*((n+1:ℕ):ℝ) else 0 := by split <;> positivity
      linarith only [h1, h2]
    have hdp (v : Nm m) : dp v ≤ m := by
      have := v.2.isLt
      unfold dp
      split <;> omega
    let 𝒞 := ((range (m+1)).filter fun a => 1 ≤ gap y a ∧ 10*gap y a ≤ 9*m).filter fun a =>
      ({ob 0 a, ob 2 (gap y a)} : Finset (Nm m)) ⊆ G
    have h𝒞 {a} (ha : a ∈ 𝒞) : a ≤ m ∧ 1 ≤ gap y a ∧ 10*gap y a ≤ 9*m ∧ (ob 0 a : Nm m) ∈ G ∧
        (ob 2 (gap y a) : Nm m) ∈ G := by
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
      have := mem_range.1 h3
      exact ⟨by omega, h4, h5, h2 (by simp), h2 (by simp)⟩
    let B₀ := 𝒞.filter fun a => a ∉ X 0
    let B₂ := 𝒞.filter fun a => gap y a ∉ X 2
    let B₁ := 𝒞.filter fun a => ((min a (m-a) : ℕ) : ℝ) < κ*m
    have b0 : B₀.card ≤ E.card := by
      refine card_le_card_of_injOn (fun a => (ob 0 a : Nm m)) (fun a ha => ?_) fun a ha b hb hab => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        obtain ⟨a1, _, _, a4, _⟩ := h𝒞 h1
        refine mem_filter.2 ⟨mem_symmDiff.2 (Or.inr ⟨a4, fun hh => h2 ((mem_objs a1).1 hh)⟩),
          hdp _, fun hh => hh.2 a4⟩
      · exact ob_inj (h𝒞 (mem_filter.1 ha).1).1 (h𝒞 (mem_filter.1 hb).1).1 hab
    have b2 : B₂.card ≤ 2*E.card := by
      have h1 : B₂.card ≤ 2*(B₂.image fun a => (ob 2 (gap y a) : Nm m)).card := by
        refine card_le_mul_card_image _ _ fun s _ => ?_
        by_contra hcon
        push_neg at hcon
        obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.1 hcon
        obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
        obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
        obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
        have g1 := h𝒞 (mem_filter.1 ha1).1
        have g2 := h𝒞 (mem_filter.1 hb1).1
        have g3 := h𝒞 (mem_filter.1 hd1).1
        have e1 := ob_inj (by omega) (by omega) (ha2.trans hb2.symm)
        have e2 := ob_inj (by omega) (by omega) (ha2.trans hd2.symm)
        unfold gap at e1 e2
        omega
      refine h1.trans (Nat.mul_le_mul_left 2 (card_le_card fun s hs => ?_))
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      obtain ⟨_, _, a3, _, a5⟩ := h𝒞 h1
      exact mem_filter.2 ⟨mem_symmDiff.2 (Or.inr ⟨a5, fun hh => h2 ((mem_objs (by omega)).1 hh)⟩),
        hdp _, fun hh => hh.2 a5⟩
    have b1 : (B₁.card : ℝ) ≤ 2*(κ*m + 1) := by
      let t := ⌊κ*m⌋₊
      have hκm : 0 ≤ κ*m := mul_nonneg (by linarith only [hκ, hc]) hm0
      have h1 : B₁ ⊆ range (t+1) ∪ (range (t+1)).image fun x => m - x := by
        intro a ha
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        have h3 : min a (m-a) ≤ t := Nat.le_floor h2.le
        have h4 := (h𝒞 h1).1
        rw [mem_union, mem_range, mem_image]
        rcases le_total a (m-a) with h5 | h5
        · left; omega
        · right; exact ⟨m-a, mem_range.2 (by omega), by omega⟩
      have h2 : B₁.card ≤ (t+1) + (t+1) := (card_le_card h1).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_range _).le (card_image_le.trans (card_range _).le)))
      have h3 : (t:ℝ) ≤ κ*m := Nat.floor_le hκm
      have h4 : (B₁.card : ℝ) ≤ ((t+1+(t+1) : ℕ) : ℝ) := Nat.cast_le.2 h2
      push_cast at h4
      linarith only [h3, h4]
    have hbad : ((B₀ ∪ B₂ ∪ B₁).card : ℝ) < 𝒞.card := by
      have h1 : (B₀ ∪ B₂ ∪ B₁).card ≤ E.card + 2*E.card + B₁.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add b0 b2)) _)
      have h2 : ((B₀ ∪ B₂ ∪ B₁).card : ℝ) ≤ ((E.card + 2*E.card + B₁.card : ℕ) : ℝ) := Nat.cast_le.2 h1
      push_cast at h2
      have h3 := hl y y1 y2
      have h4 := mul_le_mul_of_nonneg_right hρ hm0
      have h5 : 8*(κ*m) = c*m := by rw [← mul_assoc, hκ]
      refine lt_of_lt_of_le ?_ h3
      nlinarith only [h2, hE, b1, h4, h5, hm]
    obtain ⟨a, ha, hab⟩ := not_subset.1 (show ¬ 𝒞 ⊆ B₀ ∪ B₂ ∪ B₁ from fun hh =>
      absurd (Nat.cast_le (α:=ℝ).2 (card_le_card hh)) (not_le.2 hbad))
    obtain ⟨a1, a2, a3, a4, a5⟩ := h𝒞 ha
    simp only [mem_union, not_or] at hab
    have aX : a ∈ X 0 := by by_contra hh; exact hab.1.1 (mem_filter.2 ⟨ha, hh⟩)
    have dX : gap y a ∈ X 2 := by by_contra hh; exact hab.1.2 (mem_filter.2 ⟨ha, hh⟩)
    have adp : κ*m ≤ ((min a (m-a) : ℕ) : ℝ) := by
      by_contra hh; exact hab.2 (mem_filter.2 ⟨ha, not_le.1 hh⟩)
    have dm : gap y a ≤ m := by omega
    have ddp : κ*m ≤ ((m - gap y a : ℕ) : ℝ) := by
      rw [Nat.cast_sub dm]
      have h1 : (10*(gap y a : ℝ)) ≤ 9*m := by exact_mod_cast a3
      nlinarith only [h1, hκ1, hm0]
    refine of_del aX hyX dX a1 y2 (gap_comm a y) (ih _ ?_)
    have hdel := del_trip hle a1 y2 dm
    have hsub (i) : del m X (tri (ob 0 a, ob 1 y, ob 2 (gap y a))) i ⊆ X i := filter_subset _ _
    have hmem (i) : trip a y (gap y a) i ∈ X i := by fin_cases i <;> assumption
    refine ⟨fun i hi x hx => h.lab i hi x (hsub i hx), fun d hd => h.len d (hsub 2 hd), fun i => ?_, ?_,
      ?_, fun k h1 h2 => ?_⟩
    · rw [hdel, hdel, card_erase_of_mem (hmem i), card_erase_of_mem (hmem 0), h.size i]
    · have h1 (i) : ∑ x ∈ X i, x = trip a y (gap y a) i +
          ∑ x ∈ del m X (tri (ob 0 a, ob 1 y, ob 2 (gap y a))) i, x := by
        rw [hdel]; exact (add_sum_erase _ _ (hmem i)).symm
      have h2 := h.even
      rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, Fin.sum_univ_three] at h2
      have h3 : (trip a y (gap y a) 0 + trip a y (gap y a) 1 + trip a y (gap y a) 2) % 2 = 0 := by
        show (a + y + gap y a) % 2 = 0
        unfold gap; omega
      omega
    · have h1 : (del m X (tri (ob 0 a, ob 1 y, ob 2 (gap y a))) 1).filter (fun y => (ob 1 y : Nm m) ∉ G) ⊆
          ((X 1).filter fun y => (ob 1 y : Nm m) ∉ G).erase y := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        rw [hdel] at hx1
        exact mem_erase.2 ⟨(mem_erase.1 hx1).1, mem_filter.2 ⟨(mem_erase.1 hx1).2, hx2⟩⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem hy] at h2
      have h3 := h.extra
      omega
    · have h3 : (symmDiff (objs m (del m X (tri (ob 0 a, ob 1 y, ob 2 (gap y a))))) G).filter
          (fun v => dp v ≤ k ∧ ¬(v.1 = 1 ∧ v ∉ G)) ⊆
          ((symmDiff (objs m X) G).filter fun v => dp v ≤ k ∧ ¬(v.1 = 1 ∧ v ∉ G)) ∪
            if κ*m ≤ k then {ob 0 a, ob 2 (gap y a)} else ∅ := by
        intro v hv
        obtain ⟨v1, v2, v3⟩ := mem_filter.1 hv
        rw [objs_del] at v1
        rw [mem_union]
        by_cases hT : v ∈ tri (ob 0 a, ob 1 y, ob 2 (gap y a))
        · right
          have vG : v ∈ G := by
            rcases mem_symmDiff.1 v1 with hh | hh
            exacts [absurd hT (mem_sdiff.1 hh.1).2, hh.1]
          simp only [tri, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · rw [dp_label (by decide) a1] at v2
            rw [if_pos (adp.trans (Nat.cast_le.2 v2))]; simp
          · exact absurd vG hyG
          · rw [dp_length dm] at v2
            rw [if_pos (ddp.trans (Nat.cast_le.2 v2))]; simp
        · left
          refine mem_filter.2 ⟨?_, v2, v3⟩
          rcases mem_symmDiff.1 v1 with hh | hh
          · exact mem_symmDiff.2 (Or.inl ⟨(mem_sdiff.1 hh.1).1, hh.2⟩)
          · exact mem_symmDiff.2 (Or.inr ⟨hh.1, fun h => hh.2 (mem_sdiff.2 ⟨h, hT⟩)⟩)
      have h4 := h.few k h1 h2
      have h5 : ((_ : Finset (Nm m)).card : ℝ) ≤ _ :=
        Nat.cast_le.2 ((card_le_card h3).trans (card_union_le _ _))
      rw [Nat.cast_add] at h5
      by_cases hk : κ*m ≤ k
      · rw [if_pos hk] at h4 h5 ⊢
        have h6 : ((({ob 0 a, ob 2 (gap y a)} : Finset (Nm m)).card : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast card_le_two
        push_cast at h4
        linarith only [h4, h5, h6]
      · rw [if_neg hk] at h4 h5 ⊢
        rw [card_empty, Nat.cast_zero] at h5
        linarith only [h4, h5]

end LargeTrees.Place
