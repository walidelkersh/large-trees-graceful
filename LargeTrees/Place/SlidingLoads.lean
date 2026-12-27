import LargeTrees.Place.FamilyLosses
import LargeTrees.Place.IntegerTilts

/-!
# Loads of sliding components

A component slides through all positions `U < n`: one class has labels `pos U + X`, the other
`n - 1 - pos' U + X`. Summed over `U`, every label is used once (`label_left`, `label_right`), an inner edge has
every length about once, corrected by the average of the slopes at the two places where it occurs (`inner_count`),
and the same holds for contacts (`contact_left`, `contact_right`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree.Colour LargeTrees.Rows
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n w : ℕ} (hw : 0 < w)

/-- Two offsets. -/
theorem prob_pair {u v : V} (h : u ≠ v) (Q : Fin w → Fin w → Prop) :
    prob (offs V w hw) (fun X => Q (X u) (X v)) = (∑ i, ((univ.filter (Q i)).card : ℝ)/w)/w := by
  rw [prob_eq, offs, ← RandomTree.Colour.resample (fun _ : V => unif w hw) v]
  have h1 (X : V → Fin w) : mean (unif w hw) (fun j => if Q (update X v j u) (update X v j v) then (1:ℝ) else 0) =
      ((univ.filter (Q (X u))).card : ℝ)/w := by
    simp only [update_self, update_of_ne h]
    rw [← prob_eq, prob_unif]
  simp only [h1]
  refine (mean_at (fun _ : V => unif w hw) u fun i => ((univ.filter (Q i)).card : ℝ)/w).trans ?_
  unfold mean
  rw [sum_div]
  exact sum_congr rfl fun i _ => by show 1/(w:ℝ) * _ = _; ring

/-- Distance. -/
def dst (a b : ℕ) : ℕ := max a b - min a b

variable {T T' : Tilt n} {ε ε' : ℕ → ℝ} {l : ℝ}

/-- Times at which a shifted offset has a prescribed value. -/
theorem times_card (s : ℕ → ℕ) (p : ℕ → ℕ → Prop) (k : ℕ)
    (hp : ∀ U < n, ∀ j < w, p U j ↔ s U = k + 1 + j) :
    ∑ U ∈ range n, (univ.filter fun j : Fin w => p U j).card =
      ((range n).filter fun U => k < s U ∧ s U ≤ k + w).card := by
  rw [card_filter]
  refine sum_congr rfl fun U hU => ?_
  have hU := mem_range.1 hU
  split
  next h =>
    refine card_eq_one.2 ⟨⟨s U - (k+1), by omega⟩, ?_⟩
    ext j
    rw [mem_filter, mem_singleton, Fin.ext_iff, hp U hU j j.isLt]
    simp only [mem_univ, true_and]
    omega
  next h =>
    refine card_eq_zero.2 (filter_false_of_mem fun j _ hj => h ?_)
    have h1 := (hp U hU j j.isLt).1 hj
    have := j.isLt
    omega

/-- **Inner edges.** -/
theorem inner_count (h : Slope T ε l) (h' : Slope T' ε' l) (hl : l ≤ 1/100) (hw3 : 3 ≤ w) (hn : 1000*w^2 ≤ n)
    {d c c' : ℕ} (hd : 1 ≤ d) (hdn : d + 2*w + 12 ≤ n) (hc : 2*c ≤ n - d ∧ n - d ≤ 2*c + 1) (hc' : c' = n - c)
    {u v : V} (huv : u ≠ v) :
    |∑ U ∈ range n, prob (offs V w hw) (fun X => dst (T.pos U + (X u).val) (n - 1 - T'.pos U + (X v).val) = d) -
      (1 + (ε c + ε' c + ε c' + ε' c')/4)| ≤ 40/w + 200*l^2 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  let N (k : ℕ) : ℕ := ((range n).filter fun U => k < T.pos U + T'.pos U ∧ T.pos U + T'.pos U ≤ k + w).card
  have h1 : ∑ U ∈ range n, prob (offs V w hw) (fun X => dst (T.pos U + (X u).val) (n - 1 - T'.pos U + (X v).val) = d) =
      (∑ i : Fin w, ((N (n-2-i.val-d) : ℝ) + N (n-2+d-i.val))/w)/w := by
    rw [sum_congr rfl fun U _ => prob_pair hw huv fun i j => dst (T.pos U + i.val) (n - 1 - T'.pos U + j.val) = d,
      ← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_div]
    congr 1
    have h2 : ∑ U ∈ range n, (univ.filter fun j : Fin w => T.pos U + i.val + d = n - 1 - T'.pos U + j.val).card =
        N (n-2-i.val-d) := by
      convert times_card (n:=n) (w:=w) (fun U => T.pos U + T'.pos U)
        (fun U j => T.pos U + i.val + d = n - 1 - T'.pos U + j) (n-2-i.val-d) fun U hU j hj => by
          have := T'.pos_lt hU; have := i.isLt; dsimp only; omega
    have h3 : ∑ U ∈ range n, (univ.filter fun j : Fin w => T.pos U + i.val = n - 1 - T'.pos U + j.val + d).card =
        N (n-2+d-i.val) := by
      convert times_card (n:=n) (w:=w) (fun U => T.pos U + T'.pos U)
        (fun U j => T.pos U + i.val = n - 1 - T'.pos U + j + d) (n-2+d-i.val) fun U hU j hj => by
          have := T'.pos_lt hU; have := i.isLt; dsimp only; omega
    have h4 (U) : (univ.filter fun j : Fin w => dst (T.pos U + i.val) (n - 1 - T'.pos U + j.val) = d).card =
        (univ.filter fun j : Fin w => T.pos U + i.val + d = n - 1 - T'.pos U + j.val).card +
        (univ.filter fun j : Fin w => T.pos U + i.val = n - 1 - T'.pos U + j.val + d).card := by
      rw [← card_union_of_disjoint, ← filter_or]
      · congr 1
        refine filter_congr fun j _ => ?_
        unfold dst; omega
      · exact disjoint_filter.2 fun j _ h5 h6 => by omega
    have h5 : ∑ U ∈ range n, (univ.filter fun j : Fin w =>
        dst (T.pos U + i.val) (n - 1 - T'.pos U + j.val) = d).card = N (n-2-i.val-d) + N (n-2+d-i.val) := by
      rw [sum_congr rfl fun U _ => h4 U, sum_add_distrib]
      rw [h2, h3]
    rw [← Nat.cast_add, ← h5, Nat.cast_sum]
    refine sum_congr rfl fun U _ => ?_
    congr
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 20 + 100*l^2*w := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = w/2*(1 + (ε c + ε' c)/2) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = w/2*(1 + (ε c' + ε' c')/2) := ⟨_, rfl⟩
  have h2 (i : Fin w) : |((N (n-2-i.val-d) : ℝ) + N (n-2+d-i.val)) - (a + a')| ≤ 2*e := by
    have hi := i.isLt
    have g1 := Slope.window h h' hl (by omega) hn (k:=n-2-i.val-d) (c:=c) (by omega) (by
      have : |(((n-2-i.val-d : ℕ):ℤ) - 2*c : ℤ)| ≤ 2*w := by rw [abs_le]; omega
      exact_mod_cast this) (by omega)
    have g2 := Slope.window h h' hl (by omega) hn (k:=n-2+d-i.val) (c:=c') (by omega) (by
      have : |(((n-2+d-i.val : ℕ):ℤ) - 2*c' : ℤ)| ≤ 2*w := by rw [abs_le]; omega
      exact_mod_cast this) (by omega)
    rw [← ha, ← he] at g1
    rw [← ha', ← he] at g2
    have g1 : |(N (n-2-i.val-d) : ℝ) - a| ≤ e := g1
    have g2 : |(N (n-2+d-i.val) : ℝ) - a'| ≤ e := g2
    rw [abs_le] at g1 g2 ⊢
    constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2]
  rw [h1]
  have h3 : (∑ i : Fin w, ((N (n-2-i.val-d) : ℝ) + N (n-2+d-i.val))/w)/w - (1 + (ε c + ε' c + ε c' + ε' c')/4) =
      (∑ i : Fin w, (((N (n-2-i.val-d) : ℝ) + N (n-2+d-i.val)) - (a + a')))/w/w := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div, ha, ha']
    field_simp; ring
  rw [h3, abs_div, abs_div, abs_of_pos hw', div_div, div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, he]
  field_simp; ring

/-- Slopes over a window. -/
theorem slope_window (h : Slope T ε l) (hl : l ≤ 1/100) (hw1 : 1 ≤ w) (hn : 1000*w^2 ≤ n) {p : ℕ}
    (hp : p + w ≤ n) : |((T.g (p+w) : ℝ) - T.g p)/w - (1 + ε p)| ≤ 2/w := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw1
  have hn' : (0:ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have h1 := h.inc p (p+w) (Nat.le_add_right _ _) hp
  push_cast at h1
  rw [show ((p:ℝ) + w - p) = w by ring] at h1
  have h2 : 8*l*(w:ℝ)^2/n ≤ 1 := by
    rw [div_le_one hn']
    have h3 : (1000*(w:ℝ)^2) ≤ n := by exact_mod_cast hn
    have h4 : 8*l*(w:ℝ)^2 ≤ 8*(1/100)*(w:ℝ)^2 := by gcongr
    linarith only [h3, h4, sq_nonneg (w:ℝ)]
  have h3 : ((T.g (p+w) : ℝ) - T.g p)/w - (1 + ε p) = (((T.g (p+w) : ℝ) - T.g p) - w*(1 + ε p))/w := by
    field_simp
  rw [h3, abs_div, abs_of_pos hw', div_le_div_iff_of_pos_right hw']
  linarith only [h1, h2]

theorem g_diff {a b : ℕ} (hb : b ≤ n) (hab : a ≤ b) :
    (((range n).filter fun U => a ≤ T.pos U ∧ T.pos U < b).card : ℝ) = (T.g b : ℝ) - T.g a := by
  rw [T.filter_pos hb hab, Nat.card_Ico, Nat.cast_sub (T.mono hab)]

/-- **Contacts of the left class.** -/
theorem contact_left (h : Slope T ε l) (hl : l ≤ 1/100) (hw1 : 1 ≤ w) (hn : 1000*w^2 ≤ n) {a d : ℕ}
    (had : a < d) (hd : w ≤ d) (hdn : a + d + 1 ≤ n) (v : V) :
    |∑ U ∈ range n, prob (offs V w hw) (fun X => dst (T.pos U + (X v).val) a = d) - (1 + ε (a+d+1-w))| ≤ 2/w := by
  have h1 := slope_window h hl hw1 hn (p:=a+d+1-w) (by omega)
  have h2 : ∑ U ∈ range n, prob (offs V w hw) (fun X => dst (T.pos U + (X v).val) a = d) =
      ((T.g (a+d+1-w+w) : ℝ) - T.g (a+d+1-w))/w := by
    rw [← g_diff (by omega) (by omega), sum_congr rfl fun U _ =>
      prob_offs hw v fun j => dst (T.pos U + j.val) a = d, ← sum_div, ← Nat.cast_sum, card_filter]
    congr 2
    refine sum_congr rfl fun U _ => ?_
    split
    next h3 =>
      refine (congrArg card (?_ : _ = {(⟨a+d-T.pos U, by omega⟩ : Fin w)})).trans (card_singleton _)
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, dst]
      omega
    next h3 =>
      refine (congrArg card (?_ : _ = ∅)).trans card_empty
      refine eq_empty_of_forall_not_mem fun j hj => h3 ?_
      simp only [mem_filter, mem_univ, true_and, dst] at hj
      have := j.isLt
      omega
  rw [h2]; exact h1

/-- **Contacts of the right class.** -/
theorem contact_right (h : Slope T ε l) (hl : l ≤ 1/100) (hw1 : 1 ≤ w) (hn : 1000*w^2 ≤ n) {a d : ℕ}
    (had : a < d) (hdn : a + d + 1 ≤ n) (hd : w ≤ d + 1) (v : V) :
    |∑ U ∈ range n, prob (offs V w hw) (fun X => dst (n - 1 - T.pos U + (X v).val) a = d) -
      (1 + ε (n-1-(a+d)))| ≤ 2/w := by
  have h1 := slope_window h hl hw1 hn (p:=n-1-(a+d)) (by omega)
  have h2 : ∑ U ∈ range n, prob (offs V w hw) (fun X => dst (n - 1 - T.pos U + (X v).val) a = d) =
      ((T.g (n-1-(a+d)+w) : ℝ) - T.g (n-1-(a+d)))/w := by
    rw [← g_diff (by omega) (by omega), sum_congr rfl fun U _ =>
      prob_offs hw v fun j => dst (n - 1 - T.pos U + j.val) a = d, ← sum_div, ← Nat.cast_sum, card_filter]
    congr 2
    refine sum_congr rfl fun U hU => ?_
    have hU := T.pos_lt (mem_range.1 hU)
    split
    next h3 =>
      refine (congrArg card (?_ : _ = {(⟨a+d-(n-1-T.pos U), by omega⟩ : Fin w)})).trans (card_singleton _)
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, dst]
      omega
    next h3 =>
      refine (congrArg card (?_ : _ = ∅)).trans card_empty
      refine eq_empty_of_forall_not_mem fun j hj => h3 ?_
      simp only [mem_filter, mem_univ, true_and, dst] at hj
      have := j.isLt
      omega
  rw [h2]; exact h1

theorem win_one (w p x : ℕ) : win 1 w p x = if p ≤ x ∧ x < p + w then 1/(w:ℝ) else 0 := by
  unfold win
  congr 1
  exact propext ⟨fun ⟨j, h1, h2⟩ => by omega, fun h => ⟨x - p, by omega, by omega⟩⟩

/-- Labels of the left class. -/
theorem label_left {x : ℕ} (hx : x < n) (hw1 : w ≤ x + 1) :
    ∑ U ∈ range n, win 1 w (T.pos U) x = ((T.g (x+1) : ℝ) - T.g (x+1-w))/w := by
  rw [← g_diff (by omega) (by omega), card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun U _ => ?_
  rw [win_one]
  by_cases h : x + 1 - w ≤ T.pos U ∧ T.pos U < x + 1
  · rw [if_pos (by omega), if_pos h, Nat.cast_one]
  · rw [if_neg (by omega), if_neg h, Nat.cast_zero, zero_div]

/-- Labels of the right class. -/
theorem label_right {x : ℕ} (hx : x < n) (hw1 : w ≤ x + 1) :
    ∑ U ∈ range n, win 1 w (n - 1 - T.pos U) x = ((T.g (n-1-x+w) : ℝ) - T.g (n-1-x))/w := by
  rw [← g_diff (by omega) (by omega), card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun U hU => ?_
  have hU := T.pos_lt (mem_range.1 hU)
  rw [win_one]
  by_cases h : n - 1 - x ≤ T.pos U ∧ T.pos U < n - 1 - x + w
  · rw [if_pos (by omega), if_pos h, Nat.cast_one]
  · rw [if_neg (by omega), if_neg h, Nat.cast_zero, zero_div]

/-- Labels of a tilted pair. -/
theorem label_pair (hw : 0 < w) {x : ℕ} (hx : x < n) (hw1 : w ≤ x + 1) :
    ∑ U ∈ range n, win 1 w (T.pos U) x + ∑ U ∈ range n, win 1 w (n - 1 - T.partner.pos U) x = 2 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [label_left hx hw1, label_right hx hw1, ← add_div, div_eq_iff hw'.ne']
  have h1 := T.partner_sum hx hw1
  have h2 := T.mono (show x+1-w ≤ x+1 by omega)
  have h3 := T.partner.mono (show n-1-x ≤ n-1-x+w by omega)
  have h4 : ((T.g (x+1) - T.g (x+1-w) : ℕ) : ℝ) + ((T.partner.g (n-1-x+w) - T.partner.g (n-1-x) : ℕ) : ℝ) = 2*w := by
    exact_mod_cast h1
  rwa [Nat.cast_sub h2, Nat.cast_sub h3] at h4

end LargeTrees.Place
