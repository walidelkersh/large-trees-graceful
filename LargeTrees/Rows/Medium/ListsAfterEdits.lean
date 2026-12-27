import LargeTrees.Rows.Medium.Lists

/-!
# Lists after edits
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m J : ℕ} {u : C → Fin (m+1)} {ι : C' → C} {Uc : C → Prop} {H : Finset C} {ρ ν ξ c : ℝ} {G X : Finset (Nm m)}

/-- Copies lost by edits. -/
theorem Kept.count (hk : Kept ι Uc) {P Q B : C → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred B] {n₁ n₂ n₃ : ℝ}
    (hP : n₁ ≤ ((H.filter P).card : ℝ)) (hB : ((univ.filter B).card : ℝ) ≤ n₂) (hU : ((univ.filter Uc).card : ℝ) ≤ n₃) (h : ∀ a, P a → ¬ B a → Q a) :
    n₁ - n₂ - n₃ ≤ (((univ.filter fun c' => ι c' ∈ H).filter fun c' => Q (ι c')).card : ℝ) := by
  have h1 : H.filter P ⊆ (((univ.filter fun c' => ι c' ∈ H).filter fun c' => Q (ι c')).image ι ∪ univ.filter B) ∪ univ.filter Uc := by
    intro a ha
    obtain ⟨h2, h3⟩ := mem_filter.1 ha
    by_cases h4 : Uc a
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h4⟩)
    · refine mem_union_left _ ?_
      by_cases h5 : B a
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h5⟩)
      · obtain ⟨c', rfl⟩ := (hk.mem a).2 h4
        exact mem_union_left _ (mem_image.2 ⟨c', mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, h _ h3 h5⟩, rfl⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  have h3 : ((H.filter P).card : ℝ) ≤ (((univ.filter fun c' => ι c' ∈ H).filter fun c' => Q (ι c')).card : ℝ) + (univ.filter B).card + (univ.filter Uc).card := by
    exact_mod_cast h2
  linarith only [h3, hP, hB, hU]

theorem Vd_iff {v : Nm m} (h0 : v.1 ≠ 0) (h : v ∉ Vd X G) : v ∈ X ↔ v ∈ G :=
  Classical.byContradiction fun h1 => h (mem_filter.2 ⟨mem_univ _, h0, h1⟩)

theorem card_or {P Q : C → Prop} [DecidablePred P] [DecidablePred Q] {a b : ℝ} (h1 : ((univ.filter P).card : ℝ) ≤ a) (h2 : ((univ.filter Q).card : ℝ) ≤ b) :
    ((univ.filter fun c => P c ∨ Q c).card : ℝ) ≤ a + b := by
  have h3 : ((univ.filter fun c => P c ∨ Q c).card : ℝ) ≤ (univ.filter P).card + (univ.filter Q).card := by
    rw [filter_or]; exact_mod_cast card_union_le _ _
  linarith only [h1, h2, h3]

set_option maxHeartbeats 1000000 in
/-- **Lists survive edits.** -/
theorem MEd.lists (hE : MEd u ι J ρ ν G X Uc) (h : MList u J H c univ G) (hρ : 0 ≤ ρ) (hξ1 : ξ ≤ 1) (hJ : ξ * m ≤ J) (hJ' : 10 * J ≤ m)
    (hc : 0 ≤ c) (h1 : 8 * ρ ≤ c) (h2 : 4 * ν ≤ c * ξ) : MList (fun c' => u (ι c')) J (univ.filter fun c' => ι c' ∈ H) (c/2) X X := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hU := hE.rej
  have h3 : ν * m ≤ c/4 * (ξ*m) := by
    have := mul_le_mul_of_nonneg_right h2 hm0; linarith only [this]
  have hUm : ν * m ≤ c/4 * m := h3.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm0 hξ1) (by positivity))
  have hρm : 2 * (ρ * m) ≤ c/4 * m := by
    have := mul_le_mul_of_nonneg_right h1 hm0; linarith only [this]
  have hρm0 : 0 ≤ ρ * m := mul_nonneg hρ hm0
  have hcm0 : 0 ≤ c * m := mul_nonneg hc hm0
  have hd (d : Fin (m+1)) : ρ * ((m - d.val : ℕ) : ℝ) ≤ ρ * m := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le _ _)) hρ
  have hVl {x : Fin (m+1)} (hx : ((1 : Fin 3), x) ∉ Vd X G) := Vd_iff (show (1 : Fin 3) ≠ 0 by decide) hx
  have hVn {x : Fin (m+1)} (hx : ((2 : Fin 3), x) ∉ Vd X G) := Vd_iff (show (2 : Fin 3) ≠ 0 by decide) hx
  constructor
  · intro b hb
    refine le_trans ?_ (hE.kept.count (Q:=fun a => (u a).val % 2 = b) (B:=fun _ => False) (n₂:=0) (h.par b hb) (by simp) hU fun a h _ => h)
    linarith only [hUm, hρm, hρm0, hcm0]
  · intro y hy
    have h6 : ((univ.filter fun a => ((2 : Fin 3), dst y (u a)) ∈ Vd X G).card : ℝ) ≤ ρ * m :=
      le_trans (Nat.cast_le.2 (card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2, Nat.sub_le _ _⟩)) (hE.ch1 y hy m (by omega) le_rfl)
    refine le_trans ?_ (hE.kept.count (Q:=fun a => 5 * (dst y (u a)).val ≤ 2 * m ∧ ((2 : Fin 3), dst y (u a)) ∈ X) (h.lab y (mem_univ _)) h6 hU
      fun a h h' => ⟨h.1, (hVn h').2 h.2⟩)
    linarith only [hUm, hρm, hρm0, hcm0]
  · intro d d' hd1 hd2 hw hw2
    refine le_trans ?_ (hE.kept.count (Q:=fun a => ((u a).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u a) d) ∈ X) ∧ (u a).val + d'.val ≤ m ∧ ((1 : Fin 3), pl (u a) d') ∈ X)
      (h.two d d' hd1 hd2 (mem_univ _) (mem_univ _)) (card_or (hE.chp d hw (by omega)) (hE.chp d' hw2 (by omega))) hU
      fun a h h' => ⟨⟨h.1.1, (hVl fun h6 => h' (.inl ⟨h.1.1, h6⟩)).2 h.1.2⟩, h.2.1, (hVl fun h6 => h' (.inr ⟨h.2.1, h6⟩)).2 h.2.2⟩)
    linarith only [hUm, hρm, hd d, hd d', hcm0]
  · intro d hdJ hw
    refine le_trans ?_ (hE.kept.count (Q:=fun a => (u a).val + d.val ≤ m ∧ Dp (u a) d ∧ ((1 : Fin 3), pl (u a) d) ∈ X)
      (h.far d hdJ (mem_univ _)) (hE.chp d hw hdJ) hU fun a h h' => ⟨h.1, h.2.1, (hVl fun h6 => h' ⟨h.1, h6⟩).2 h.2.2⟩)
    have h6 : ξ * m ≤ ((m - d.val : ℕ) : ℝ) := hJ.trans (Nat.cast_le.2 (by omega))
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ c/4 by positivity)
    have h8 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (m - d.val))
    have h9 : 0 ≤ ρ * ((m - d.val : ℕ) : ℝ) := by positivity
    have h10 : 0 ≤ c * ((m - d.val : ℕ) : ℝ) := by positivity
    linarith only [h7, h8, h9, h10, h3]
  · intro d d₂ hd1 hd2 hw hw2
    refine le_trans ?_ (hE.kept.count (Q:=fun a => (9 * m ≤ 20 * (u a).val ∧ 20 * (u a).val ≤ 11 * m) ∧ ((1 : Fin 3), pl (u a) d) ∈ X ∧ ((1 : Fin 3), mi (u a) d₂) ∈ X)
      (h.mid d d₂ hd1 hd2 (mem_univ _) (mem_univ _)) (card_or (hE.chp d hw (by omega)) (hE.chm d₂ hw2 (by omega))) hU
      fun a h h' => ⟨h.1, (hVl fun h6 => h' (.inl ⟨by omega, h6⟩)).2 h.2.1, (hVl fun h6 => h' (.inr ⟨by omega, h6⟩)).2 h.2.2⟩)
    linarith only [hUm, hρm, hd d, hd d₂, hcm0]
  · intro a ha b hb
    have h4 := h.dl a ha b hb
    let F := (wd m).filter fun d => ((2 : Fin 3), d) ∈ G ∧ ((1 : Fin 3), xo a d) ∈ G ∧ d.val % 2 = b
    let F' := (wd m).filter fun d => ((2 : Fin 3), d) ∈ X ∧ ((1 : Fin 3), xo a d) ∈ X ∧ d.val % 2 = b
    have hall : ((Vd X G).card : ℝ) ≤ ρ * m :=
      le_trans (Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2 ⟨hv, by unfold dp; split <;> omega⟩)) (hE.few m (by omega) le_rfl)
    have e1 : ((wd m).filter fun d => ((2 : Fin 3), d) ∈ Vd X G).card ≤ (Vd X G).card :=
      card_le_card_of_injOn (fun d => ((2 : Fin 3), d)) (fun d hd => mem_coe.2 (mem_filter.1 (mem_coe.1 hd)).2) fun d _ d' _ he => (Prod.ext_iff.1 he).2
    have e2 : ((wd m).filter fun d => ((1 : Fin 3), xo a d) ∈ Vd X G).card ≤ (Vd X G).card :=
      card_le_card_of_injOn (fun d => ((1 : Fin 3), xo a d)) (fun d hd => mem_coe.2 (mem_filter.1 (mem_coe.1 hd)).2) fun d hd d' hd' he =>
        xo_inj a (mem_filter.1 (mem_coe.1 hd)).1 (mem_filter.1 (mem_coe.1 hd')).1 (Prod.ext_iff.1 he).2
    have e3 : F ⊆ (F' ∪ (wd m).filter fun d => ((2 : Fin 3), d) ∈ Vd X G) ∪ (wd m).filter fun d => ((1 : Fin 3), xo a d) ∈ Vd X G := by
      intro d hd
      obtain ⟨h5, h6, h7, h8⟩ := mem_filter.1 hd
      by_cases h9 : ((1 : Fin 3), xo a d) ∈ Vd X G
      · exact mem_union_right _ (mem_filter.2 ⟨h5, h9⟩)
      · refine mem_union_left _ ?_
        by_cases h10 : ((2 : Fin 3), d) ∈ Vd X G
        · exact mem_union_right _ (mem_filter.2 ⟨h5, h10⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨h5, (hVn h10).2 h6, (hVl h9).2 h7, h8⟩)
    have e4 : F.card ≤ F'.card + (Vd X G).card + (Vd X G).card :=
      (card_le_card e3).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left e1 _)) e2))
    have e5 : (F.card : ℝ) ≤ F'.card + (Vd X G).card + (Vd X G).card := by exact_mod_cast e4
    have e6 : c * m ≤ (F.card : ℝ) := h4
    show c/2 * m ≤ (F'.card : ℝ)
    have e7 : 0 ≤ c * m := mul_nonneg hc hm0
    linarith only [e5, e6, e7, hall, hρm]

end LargeTrees.Rows
