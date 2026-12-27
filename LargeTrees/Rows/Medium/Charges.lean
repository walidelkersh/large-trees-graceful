import LargeTrees.Rows.Medium.BaseLoads
import LargeTrees.Rows.Medium.Finish

/-!
# Charges by pairs of objects and by weights of copies
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open RandomTree.Rounding (link load)
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)}

/-- Number of rows through two objects. -/
def rc (u : C → Fin (m+1)) (s v : Md C m) : ℝ :=
  ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e).card : ℝ)

/-- Charge of the set `Z` at `s`. -/
def cg (u : C → Fin (m+1)) (Z : Finset (Md C m)) (s : Md C m) : ℝ := ∑ v ∈ Z.erase s, rc u s v

theorem rc_nonneg (s v : Md C m) : 0 ≤ rc u s v := Nat.cast_nonneg _

theorem cg_mono {Z Z' : Finset (Md C m)} (h : Z ⊆ Z') (s : Md C m) : cg u Z s ≤ cg u Z' s :=
  sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ h) fun v _ _ => rc_nonneg s v

theorem cg_union (Z Z' : Finset (Md C m)) (s : Md C m) : cg u (Z ∪ Z') s ≤ cg u Z s + cg u Z' s := by
  unfold cg
  rw [erase_union_distrib, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => rc_nonneg s v)

/-- All rows through `s`, counted with their objects. -/
theorem sum_rc {B : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) (s : Md C m) : ∑ v, rc u s v ≤ 6 * B * m := by
  obtain ⟨V, hV⟩ : ∃ V : Finset (Md C m × Md C m × Md C m), V = univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e := ⟨_, rfl⟩
  have hVc : (V.card : ℝ) ≤ 2 * B * m := by rw [hV]; exact one_obj hB hm hC s
  have h2 (v) : rc u s v = ((V.filter fun e => v ∈ tri e).card : ℝ) := by
    rw [hV, filter_filter]; unfold rc; simp only [and_assoc]
  have h3 : ∑ v : Md C m, (V.filter fun e => v ∈ tri e).card = ∑ e ∈ V, ((univ : Finset (Md C m)).filter fun v => v ∈ tri e).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=V) fun v e => v ∈ tri e
  have h4 : ∑ e ∈ V, ((univ : Finset (Md C m)).filter fun v => v ∈ tri e).card ≤ V.card * 3 :=
    sum_le_card_nsmul _ _ 3 fun e _ => (card_le_card fun s hs => (mem_filter.1 hs).2).trans card_le_three
  have h5 : ((∑ v : Md C m, (V.filter fun e => v ∈ tri e).card : ℕ) : ℝ) ≤ V.card * 3 := by rw [h3]; exact_mod_cast h4
  rw [Nat.cast_sum] at h5
  simp only [h2]
  linarith only [h5, hVc]

theorem rc_le {O : ℝ} (hO : 1 ≤ O) (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) {s v : Md C m} (h : s ≠ v) :
    rc u s v ≤ 2 * O := two_objs hO hocc h

/-- A copy and a second object lie in at most two rows. -/
theorem rc_copy (c : C) {s : Md C m} (h : s ≠ pc c) : rc u s (pc c) ≤ 2 := by
  unfold rc
  rw [card_rows, sum_eq_single c (fun c' _ hc => sum_eq_zero fun x _ => if_neg fun h => hc (mem_rw_pc.1 h.2)) (fun h => absurd (mem_univ _) h)]
  rcases s with c₀ | y | d
  · refine (le_of_eq (sum_eq_zero fun x _ => if_neg fun h1 => h ?_)).trans zero_le_two
    rw [mem_rw_pc.1 h1.1]; rfl
  · refine le_trans (sum_le_sum (g:=fun x => if x = y then (1:ℝ) else 0) fun x _ => ?_) (by rw [sum_ite_eq', if_pos (mem_univ _)]; norm_num)
    dsimp only
    by_cases h1 : x = y
    · rw [if_pos h1]; split <;> norm_num
    · rw [if_neg h1, if_neg fun h2 => h1 (mem_rw_lb.1 h2.1)]
  · refine le_trans (sum_le_sum fun x _ => ?_) (two_lab (u c) d)
    by_cases h1 : dst x (u c) = d
    · rw [if_pos h1]; split <;> norm_num
    · rw [if_neg h1, if_neg fun h2 => h1 (mem_rw_ln.1 h2.1)]

theorem cg_copies {K : Finset C} (s : Md C m) : cg u (K.image pc) s ≤ 2 * K.card := by
  unfold cg
  refine (sum_le_card_nsmul _ _ 2 fun v hv => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_erase.1 hv
    obtain ⟨c, _, rfl⟩ := mem_image.1 h2
    exact rc_copy c h1.symm
  · rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((card_le_card (erase_subset _ _)).trans card_image_le)) zero_le_two

/-- **Lists lose at most the charge.** -/
theorem list_loss {F : Finset (Md C m × Md C m × Md C m)} {s : Md C m} (hF : ∀ e ∈ F, (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e) (Z : Finset (Md C m)) :
    (F.card : ℝ) - cg u Z s ≤ ((F.filter fun e => ∀ v ∈ tri e, v ≠ s → v ∉ Z).card : ℝ) := by
  have h1 : (F.filter fun e => ¬ ∀ v ∈ tri e, v ≠ s → v ∉ Z) ⊆ (Z.erase s).biUnion fun v =>
      univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e := fun e he => by
    obtain ⟨h2, h3⟩ := mem_filter.1 he
    push_neg at h3
    obtain ⟨v, h4, h5, h6⟩ := h3
    exact mem_biUnion.2 ⟨v, mem_erase.2 ⟨h5, h6⟩, mem_filter.2 ⟨mem_univ _, (hF e h2).1, (hF e h2).2, h4⟩⟩
  have h2 : ((F.filter fun e => ¬ ∀ v ∈ tri e, v ≠ s → v ∉ Z).card : ℝ) ≤ cg u Z s := by
    unfold cg rc
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  have h3 : (F.card : ℝ) = ((F.filter fun e => ∀ v ∈ tri e, v ≠ s → v ∉ Z).card : ℝ) + ((F.filter fun e => ¬ ∀ v ∈ tri e, v ≠ s → v ∉ Z).card : ℝ) := by
    exact_mod_cast (filter_card_add_filter_neg_card_eq_card (s:=F) fun e => ∀ v ∈ tri e, v ≠ s → v ∉ Z).symm
  linarith only [h2, h3]

/-- **Loads lose at most the charge.** -/
theorem load_loss {w₀ : Nm m × Nm m × Nm m → ℝ} {b₀ : ℝ} (hw : ∀ e, 0 ≤ w₀ e) (hb : 0 ≤ b₀) (hwB : ∀ e, w₀ e ≤ b₀)
    (hrow : ∀ e, w₀ e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) {E Z : Finset (Md C m)} {s : Md C m} (hs : s ∉ Z) :
    load tri (cut (wM w₀ u) E) s - b₀ * cg u Z s ≤ load tri (cut (wM w₀ u) (E \ Z)) s ∧
      load tri (cut (wM w₀ u) (E \ Z)) s ≤ load tri (cut (wM w₀ u) E) s := by
  have hn (e) : 0 ≤ wM w₀ u e := hw _
  constructor
  · have h1 : b₀ * cg u Z s = ∑ e : Md C m × Md C m × Md C m, ∑ v ∈ Z.erase s,
        if (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e then b₀ else 0 := by
      unfold cg rc
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sub_le_iff_le_add, h1, load_eq, load_eq, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have h0 (v) : 0 ≤ if (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e then b₀ else 0 := by split; exact hb; exact le_rfl
    have hS : 0 ≤ ∑ v ∈ Z.erase s, if (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e then b₀ else 0 := sum_nonneg fun v _ => h0 v
    have hc : 0 ≤ if s ∈ tri e then cut (wM w₀ u) (E \ Z) e else 0 := by split; exact cut_nonneg hn _ e; exact le_rfl
    by_cases h2 : s ∈ tri e ∧ tri e ⊆ E ∧ wM w₀ u e ≠ 0
    · obtain ⟨h2, h3, h4⟩ := h2
      by_cases h5 : tri e ⊆ E \ Z
      · rw [if_pos h2, if_pos h2]
        unfold cut
        rw [if_pos h3, if_pos h5]
        exact le_add_of_nonneg_right hS
      · obtain ⟨v, hv, hv'⟩ := not_subset.1 h5
        have h6 : v ∈ Z := Classical.byContradiction fun h6 => hv' (mem_sdiff.2 ⟨h3 hv, h6⟩)
        have h7 : v ≠ s := fun h => hs (h ▸ h6)
        have h8 := single_le_sum (f:=fun v => if (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e then b₀ else 0) (fun v _ => h0 v) (mem_erase.2 ⟨h7, h6⟩)
        dsimp only at h8
        rw [if_pos ⟨wM_row hrow h4, h2, hv⟩] at h8
        have h9 : (if s ∈ tri e then cut (wM w₀ u) E e else 0) ≤ b₀ := by
          rw [if_pos h2]; unfold cut; rw [if_pos h3]; exact hwB _
        linarith only [h8, h9, hc]
    · have h3 : (if s ∈ tri e then cut (wM w₀ u) E e else 0) = 0 := by
        unfold cut
        by_cases h4 : s ∈ tri e
        · rw [if_pos h4]
          by_cases h5 : tri e ⊆ E
          · rw [if_pos h5]; exact not_not.1 fun h6 => h2 ⟨h4, h5, h6⟩
          · rw [if_neg h5]
        · rw [if_neg h4]
      rw [h3]; exact add_nonneg hc hS
  · rw [load_eq, load_eq]
    refine sum_le_sum fun e _ => ?_
    split
    · unfold cut
      by_cases h1 : tri e ⊆ E \ Z
      · rw [if_pos h1, if_pos (h1.trans sdiff_subset)]
      · rw [if_neg h1]; split; exact hn e; exact le_rfl
    · exact le_rfl

section weights
variable {ω : C → ℝ} {F : C → Finset (Md C m)}

/-- Charge of the object `w` for weighted copies `c` with attached objects `F c`. -/
def wc (ω : C → ℝ) (F : C → Finset (Md C m)) (w : Md C m) : ℝ := ∑ c, if w ∈ F c then ω c else 0

theorem wc_nonneg (hω : ∀ c, 0 ≤ ω c) (w : Md C m) : 0 ≤ wc ω F w := sum_nonneg fun c _ => by split; exact hω c; exact le_rfl

theorem sum_wc (hω : ∀ c, 0 ≤ ω c) (h1 : ∑ c, ω c ≤ 1) (hF : ∀ c, ω c ≠ 0 → (F c).card ≤ 3) : ∑ w, wc ω F w ≤ 3 := by
  unfold wc
  rw [sum_comm]
  calc _ ≤ ∑ c, 3 * ω c := sum_le_sum fun c _ => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        by_cases h : ω c = 0
        · rw [h, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF c h) (hω c)
    _ ≤ 3 := by rw [← mul_sum]; linarith only [h1]

/-- Weight of the copies that meet `T`. -/
theorem wc_hit (hω : ∀ c, 0 ≤ ω c) (T : Finset (Md C m)) : ∑ c, (if ∃ w ∈ F c, w ∈ T then ω c else 0) ≤ ∑ w ∈ T, wc ω F w := by
  unfold wc
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  have h0 (w) : 0 ≤ if w ∈ F c then ω c else 0 := by split; exact hω c; exact le_rfl
  split
  · next h =>
      obtain ⟨w, h1, h2⟩ := h
      have h3 := single_le_sum (f:=fun w => if w ∈ F c then ω c else 0) (fun w _ => h0 w) h2
      dsimp only at h3
      rwa [if_pos h1] at h3
  · exact sum_nonneg fun w _ => h0 w

/-- Point masses bound the influence. -/
theorem wc_point {θ : C → ℝ} {S : Finset C} {ε : ℝ} (hω : ∀ c, 0 ≤ ω c) (hθ : ∀ c, ω c ≤ if c ∈ S then θ c else 0)
    (hpt : ∀ a, ∑ c ∈ S, (if u c = a then θ c else 0) ≤ ε) (hε : 0 ≤ ε) {w : Md C m} {A : Finset (Fin (m+1))} (hA : A.card ≤ 2)
    (h : ∀ c, ω c ≠ 0 → w ∈ F c → u c ∈ A) : wc ω F w ≤ 2 * ε := by
  have h0 (c) : 0 ≤ if c ∈ S then θ c else 0 := (hω c).trans (hθ c)
  calc _ ≤ ∑ c, ∑ a ∈ A, if u c = a then (if c ∈ S then θ c else 0) else 0 := sum_le_sum fun c _ => by
        rw [sum_ite_eq]
        by_cases h1 : w ∈ F c
        · rw [if_pos h1]
          by_cases h2 : ω c = 0
          · rw [h2]; split; exact h0 c; exact le_rfl
          · rw [if_pos (h c h2 h1)]; exact hθ c
        · rw [if_neg h1]; split; exact h0 c; exact le_rfl
    _ = ∑ a ∈ A, ∑ c ∈ S, if u c = a then θ c else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter_add_sum_filter_not univ (fun c => c ∈ S), filter_mem_eq_inter, univ_inter,
          sum_eq_zero (s:=univ.filter fun c => ¬ c ∈ S) fun c hc => by rw [if_neg (mem_filter.1 hc).2, ite_self], add_zero]
        exact sum_congr rfl fun c hc => by rw [if_pos hc]
    _ ≤ ∑ _a ∈ A, ε := sum_le_sum fun a _ => hpt a
    _ ≤ 2 * ε := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hε

end weights

end LargeTrees.Rows
