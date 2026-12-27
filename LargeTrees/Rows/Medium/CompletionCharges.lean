import LargeTrees.Rows.Medium.Copies

/-!
# Charges of the completion lists
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)}

omit [Fintype C] in
theorem mem_rw_pc {c₀ c : C} {x : Fin (m+1)} : pc c₀ ∈ tri (rw' u x c) ↔ c = c₀ := by simp [tri, rw', pc, lb, ln, eq_comm]
omit [Fintype C] in
theorem mem_rw_lb {y x : Fin (m+1)} {c : C} : lb y ∈ tri (rw' u x c) ↔ x = y := by simp [tri, rw', pc, lb, ln, eq_comm]
omit [Fintype C] in
theorem mem_rw_ln {d x : Fin (m+1)} {c : C} : ln d ∈ tri (rw' u x c) ↔ dst x (u c) = d := by simp [tri, rw', pc, lb, ln, eq_comm]

/-- Number of rows with a property. -/
theorem card_rows (P : Md C m × Md C m × Md C m → Prop) [DecidablePred P] : ((univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ P e).card : ℝ) =
    ∑ c : C, ∑ x, if P (rw' u x c) then (1:ℝ) else 0 := by
  rw [← Fintype.sum_prod_type' (f:=fun c x => if P (rw' u x c) then (1:ℝ) else 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  symm
  refine card_bij (fun z _ => rw' u z.2 z.1) (fun z hz => mem_filter.2 ⟨mem_univ _, rw'_row _ _, (mem_filter.1 hz).2⟩) (fun z _ z' _ h => ?_) fun e he => ?_
  · have h1 := Prod.ext_iff.1 h
    exact Prod.ext (pc_inj h1.1) (lb_inj (Prod.ext_iff.1 h1.2).1)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 he
    obtain ⟨x, c, rfl⟩ := row_form h1
    exact ⟨(c, x), mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

/-- At most two labels at a given distance. -/
theorem two_lab (a d : Fin (m+1)) : ∑ x : Fin (m+1), (if dst x a = d then (1:ℝ) else 0) ≤ 2 := by
  have h := sum_dst_le (F:=fun _ => (1:ℝ)) (β:=1) (fun _ => zero_le_one) (fun _ => le_rfl) a d
  simpa only [one_mul, mul_one] using h

/-- Rows through two objects. -/
theorem two_objs {O : ℝ} (hO : 1 ≤ O) (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) {s t : Md C m} (hst : s ≠ t) :
    ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ t ∈ tri e).card : ℝ) ≤ 2 * O := by
  rw [card_rows]
  have key : ∀ s t : Md C m, s ≠ t → (∃ i j, (med u).part s = i ∧ (med u).part t = j ∧ i ≤ j) →
      ∑ c : C, ∑ x, (if s ∈ tri (rw' u x c) ∧ t ∈ tri (rw' u x c) then (1:ℝ) else 0) ≤ 2 * O := by
    rintro (c₀ | y | d) (c₁ | y₁ | d₁) hne ⟨i, j, hi, hj, hij⟩
    · refine (le_of_eq (sum_eq_zero fun c _ => sum_eq_zero fun x _ => if_neg fun h => ?_)).trans (by positivity)
      exact hne (congrArg pc ((mem_rw_pc.1 h.1).symm.trans (mem_rw_pc.1 h.2)))
    · have h1 (c : C) : ∑ x, (if (pc c₀ : Md C m) ∈ tri (rw' u x c) ∧ lb y₁ ∈ tri (rw' u x c) then (1:ℝ) else 0) = if c = c₀ then 1 else 0 := by
        simp only [mem_rw_pc, mem_rw_lb]
        by_cases h : c = c₀ <;> simp [h]
      refine (sum_congr rfl fun c _ => h1 c).trans_le ?_
      rw [sum_ite_eq', if_pos (mem_univ _)]; linarith
    · have h1 (c : C) : ∑ x, (if (pc c₀ : Md C m) ∈ tri (rw' u x c) ∧ ln d₁ ∈ tri (rw' u x c) then (1:ℝ) else 0) ≤ if c = c₀ then 2 else 0 := by
        simp only [mem_rw_pc, mem_rw_ln]
        by_cases h : c = c₀
        · simp only [h, true_and, if_true]; exact two_lab _ _
        · simp [h]
      refine (sum_le_sum fun c _ => h1 c).trans ?_
      rw [sum_ite_eq', if_pos (mem_univ _)]; linarith
    · have h1 : (1 : Fin 3) ≤ 0 := by have := hij; rw [← hi, ← hj] at this; exact this
      exact absurd h1 (by decide)
    · refine (le_of_eq (sum_eq_zero fun c _ => sum_eq_zero fun x _ => if_neg fun h => ?_)).trans (by positivity)
      exact hne (congrArg lb ((mem_rw_lb.1 h.1).symm.trans (mem_rw_lb.1 h.2)))
    · have h1 (c : C) : ∑ x, (if (lb y : Md C m) ∈ tri (rw' u x c) ∧ ln d₁ ∈ tri (rw' u x c) then (1:ℝ) else 0) ≤
          (if u c = pl y d₁ then 1 else 0) + if u c = mi y d₁ then 1 else 0 := by
        simp only [mem_rw_lb, mem_rw_ln]
        rw [sum_eq_single y (fun x _ hx => if_neg fun h => hx h.1) (fun h => absurd (mem_univ _) h)]
        by_cases h : dst y (u c) = d₁
        · rw [if_pos ⟨rfl, h⟩]
          have h2 := congrArg Fin.val h
          simp only [dst] at h2
          rcases Nat.le_total y.val (u c).val with h3 | h3
          · rw [if_pos (Fin.ext (by simp only [pl]; omega))]; split <;> norm_num
          · rw [if_pos (show u c = mi y d₁ from Fin.ext (by simp only [mi]; omega))]; split <;> norm_num
        · rw [if_neg fun h' => h h'.2]; split <;> split <;> norm_num
      refine (sum_le_sum fun c _ => h1 c).trans ?_
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      linarith only [hocc (pl y d₁), hocc (mi y d₁)]
    · have h1 : (2 : Fin 3) ≤ 0 := by have := hij; rw [← hi, ← hj] at this; exact this
      exact absurd h1 (by decide)
    · have h1 : (2 : Fin 3) ≤ 1 := by have := hij; rw [← hi, ← hj] at this; exact this
      exact absurd h1 (by decide)
    · refine (le_of_eq (sum_eq_zero fun c _ => sum_eq_zero fun x _ => if_neg fun h => ?_)).trans (by positivity)
      exact hne (congrArg ln ((mem_rw_ln.1 h.1).symm.trans (mem_rw_ln.1 h.2)))
  rcases le_total ((med u).part s) ((med u).part t) with h | h
  · exact key s t hst ⟨_, _, rfl, rfl, h⟩
  · refine (le_of_eq (sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_)).trans (key t s hst.symm ⟨_, _, rfl, rfl, h⟩)
    by_cases h1 : s ∈ tri (rw' u x c) <;> by_cases h2 : t ∈ tri (rw' u x c) <;> simp [h1, h2]

/-- **Charges from ordinary objects.** -/
theorem spill_ord {δ : Md C m → ℝ} (hδ : ∀ s, 0 ≤ δ s) {D η ε₃ : ℝ} (hη0 : 0 ≤ η) (hε3 : 0 ≤ ε₃) (d0 : ∑ c : C, δ (pc c) ≤ D) (d1 : ∑ y, δ (lb y) ≤ D)
    (d2 : ∑ d, δ (ln d) ≤ D) (hη : ∀ d, δ (ln d) ≤ η)
    (edge : ∀ d : Fin (m+1), ∑ c : C, ∑ y, (if dst y (u c) = d then δ (lb y) else 0) ≤ ε₃) (t : Md C m) :
    ∑ s ∈ univ.erase t, δ s * ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ t ∈ tri e).card : ℝ) ≤
      3 * D + Fintype.card C * η + ε₃ := by
  have hD : 0 ≤ D := (sum_nonneg fun c _ => hδ _).trans d0
  have hC : 0 ≤ Fintype.card C * η := mul_nonneg (Nat.cast_nonneg _) hη0
  have h1 : ∑ s ∈ univ.erase t, δ s * ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ t ∈ tri e).card : ℝ) =
      ∑ c : C, ∑ x, if t ∈ tri (rw' u x c) then ∑ s ∈ (tri (rw' u x c)).erase t, δ s else 0 := by
    simp only [card_rows, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : t ∈ tri (rw' u x c)
    · rw [if_pos h]
      have h2 : (tri (rw' u x c)).erase t ⊆ univ.erase t := erase_subset_erase _ (subset_univ _)
      rw [← sum_subset h2 fun s hs hs' => ?_]
      · exact sum_congr rfl fun s hs => by rw [if_pos ⟨mem_of_mem_erase hs, h⟩, mul_one]
      · rw [if_neg fun h3 => hs' (mem_erase.2 ⟨ne_of_mem_erase hs, h3.1⟩), mul_zero]
    · rw [if_neg h]
      exact sum_eq_zero fun s _ => by rw [if_neg fun h3 => h h3.2, mul_zero]
  rw [h1]
  have htri (x c) : tri (rw' u x c) = {pc c, lb x, ln (dst x (u c))} := rfl
  rcases t with c₀ | y₀ | d₀
  · have h2 (c x) : (if (pc c₀ : Md C m) ∈ tri (rw' u x c) then ∑ s ∈ (tri (rw' u x c)).erase (pc c₀), δ s else 0) =
        if c = c₀ then δ (lb x) + δ (ln (dst x (u c₀))) else 0 := by
      by_cases h : c = c₀
      · rw [if_pos (mem_rw_pc.2 h), if_pos h, h, htri, erase_insert (by simp [pc, lb, ln]), sum_pair (by simp [lb, ln])]
      · rw [if_neg fun h' => h (mem_rw_pc.1 h'), if_neg h]
    refine (le_of_eq (sum_congr rfl fun c _ => sum_congr rfl fun x _ => h2 c x)).trans ?_
    rw [sum_eq_single c₀ (fun c _ hc => sum_eq_zero fun x _ => if_neg hc) (fun h => absurd (mem_univ _) h)]
    simp only [if_true, sum_add_distrib]
    have h3 := two_to_one (A:=univ) (D:=univ) (u c₀) (F:=fun d => δ (ln d)) (fun d => hδ _) (fun _ _ => mem_univ _)
    linarith only [h3, d1, d2, hC, hε3]
  · have h2 (c x) : (if (lb y₀ : Md C m) ∈ tri (rw' u x c) then ∑ s ∈ (tri (rw' u x c)).erase (lb y₀), δ s else 0) =
        if x = y₀ then δ (pc c) + δ (ln (dst y₀ (u c))) else 0 := by
      by_cases h : x = y₀
      · have h4 : ({pc c, lb y₀, ln (dst y₀ (u c))} : Finset (Md C m)).erase (lb y₀) = {pc c, ln (dst y₀ (u c))} := by
          ext v; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [pc, lb, ln]
        rw [if_pos (mem_rw_lb.2 h), if_pos h, h, htri, h4, sum_pair (by simp [pc, ln])]
      · rw [if_neg fun h' => h (mem_rw_lb.1 h'), if_neg h]
    refine (le_of_eq (sum_congr rfl fun c _ => sum_congr rfl fun x _ => h2 c x)).trans ?_
    simp only [sum_ite_eq', mem_univ, if_true, sum_add_distrib]
    have h3 : ∑ c : C, δ (ln (dst y₀ (u c))) ≤ Fintype.card C * η :=
      (sum_le_card_nsmul _ _ η fun c _ => hη _).trans_eq (by rw [card_univ, nsmul_eq_mul])
    linarith only [h3, d0, hD, hε3]
  · have h2 (c x) : (if (ln d₀ : Md C m) ∈ tri (rw' u x c) then ∑ s ∈ (tri (rw' u x c)).erase (ln d₀), δ s else 0) =
        (if dst x (u c) = d₀ then δ (pc c) else 0) + if dst x (u c) = d₀ then δ (lb x) else 0 := by
      by_cases h : dst x (u c) = d₀
      · have h4 : ({pc c, lb x, ln d₀} : Finset (Md C m)).erase (ln d₀) = {pc c, lb x} := by
          ext v; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [pc, lb, ln]
        rw [if_pos (mem_rw_ln.2 h), if_pos h, if_pos h, htri, h, h4, sum_pair (by simp [pc, lb])]
      · rw [if_neg fun h' => h (mem_rw_ln.1 h'), if_neg h, if_neg h, add_zero]
    refine (le_of_eq (sum_congr rfl fun c _ => sum_congr rfl fun x _ => h2 c x)).trans ?_
    simp only [sum_add_distrib]
    have h3 : ∑ c : C, ∑ x, (if dst x (u c) = d₀ then δ (pc c) else 0) ≤ 2 * D := by
      calc _ = ∑ c : C, δ (pc c) * ∑ x, (if dst x (u c) = d₀ then (1:ℝ) else 0) := sum_congr rfl fun c _ => by
            rw [mul_sum]; exact sum_congr rfl fun x _ => by split <;> simp
        _ ≤ ∑ c : C, δ (pc c) * 2 := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (two_lab _ _) (hδ _)
        _ ≤ _ := by rw [← sum_mul]; linarith only [d0]
    linarith only [h3, edge d₀, hD, hC]

end LargeTrees.Rows
