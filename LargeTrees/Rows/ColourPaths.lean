import LargeTrees.Rows.ColourConcentration
import LargeTrees.Rows.Occupy

/-!
# Coloured paths

The labels and lengths used by a path, as a pattern of coloured integers, and the influence of one integer on the weight
of the paths with prescribed ends.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {K : ℕ → Fin (m+1) → C → ℝ}

/-- Interior labels and lengths of a path. -/
def pat (u : C → Fin (m+1)) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : Finset (Nm m) :=
  (univ.filter fun j : Fin l => 1 ≤ j.val).image (fun j : Fin l => ((1 : Fin 3), lab u s e j)) ∪
    univ.image fun j : Fin l => ((2 : Fin 3), dst (lab u s e j) (u (e j)))

omit [Fintype C] in
theorem card_pat (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : (pat u s e).card ≤ 2 * l := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s:=univ.filter fun j : Fin l => 1 ≤ j.val) (f:=fun j : Fin l => ((1 : Fin 3), lab u s e j))
  have h2 := card_image_le (s:=(univ : Finset (Fin l))) (f:=fun j : Fin l => ((2 : Fin 3), dst (lab u s e j) (u (e j))))
  have h3 := card_filter_le (univ : Finset (Fin l)) fun j => 1 ≤ j.val
  rw [card_univ, Fintype.card_fin] at h2 h3
  omega

/-- Scaled weight of the paths from `s` to `t`. -/
def pw (u : C → Fin (m+1)) (K : ℕ → Fin (m+1) → C → ℝ) (s t : Fin (m+1)) {l : ℕ} (e : Fin l → C) : ℝ :=
  ((m+1 : ℕ) : ℝ) * if lab u s e l = t then wtp u K s e else 0

omit [Fintype C] in
theorem pw_nonneg (hK : ∀ j x c, 0 ≤ K j x c) (s t : Fin (m+1)) {l : ℕ} (e : Fin l → C) : 0 ≤ pw u K s t e :=
  mul_nonneg (Nat.cast_nonneg _) (by split; exact wtp_nonneg hK s e; exact le_rfl)

theorem sum_pw (s t : Fin (m+1)) (l : ℕ) : ∑ e : Fin l → C, pw u K s t e = ((m+1 : ℕ) : ℝ) * flow u K (dl s) l t := by
  unfold pw; rw [← mul_sum, path_sum]

omit [Fintype C] in
/-- What a path of positive weight looks like. -/
theorem pw_ne {s t : Fin (m+1)} {l : ℕ} {e : Fin l → C} (h : pw u K s t e ≠ 0) :
    lab u s e l = t ∧ ∀ j : Fin l, ok (lab u s e j) (u (e j)) ∧ K j (lab u s e j) (e j) ≠ 0 := by
  have h1 := right_ne_zero_of_mul h
  have h2 : lab u s e l = t := Classical.byContradiction fun h2 => h1 (if_neg h2)
  rw [if_pos h2] at h1
  refine ⟨h2, fun j => ?_⟩
  have h3 := prod_ne_zero_iff.1 h1 j (mem_univ j)
  have h4 : ok (lab u s e j) (u (e j)) := Classical.byContradiction fun h4 => h3 (if_neg h4)
  rw [if_pos h4] at h3
  exact ⟨h4, h3⟩

variable {θ : C → ℝ} {G : ℕ → Finset C} {L p l₀ r : ℕ} {ε c₀ : ℝ}

/-- **Influence of one integer.** -/
theorem Centres.infl_le (h : Centres u θ G L p l₀ r ε c₀) (hK : ∀ j x c, 0 ≤ K j x c) {i l : ℕ}
    (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + l ≤ L) (hl : 2*p ≤ l) (h1 : 1 ≤ l)
    (s t : Fin (m+1)) (v : Nm m) : infl (fun e : Fin l → C => pat u s e) (pw u K s t) v ≤ l * (9 * ε) := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have he := h.eps_nonneg (i:=i) (by omega)
  let A (j : Fin l) (e : Fin l → C) : ℝ := if 1 ≤ j.val ∧ lab u s e j = v.2 then pw u K s t e else 0
  let B (j : Fin l) (e : Fin l → C) : ℝ := if dst (lab u s e j) (u (e j)) = v.2 then pw u K s t e else 0
  have hA0 (j e) : 0 ≤ A j e := by simp only [A]; split; exact pw_nonneg hK s t e; exact le_rfl
  have hB0 (j e) : 0 ≤ B j e := by simp only [B]; split; exact pw_nonneg hK s t e; exact le_rfl
  have key (e : Fin l → C) : (if v ∈ pat u s e then pw u K s t e else 0) ≤ ∑ j, (A j e + B j e) := by
    split
    next hv =>
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg (hA0 j e) (hB0 j e)) (mem_univ j))
        have : A j e = pw u K s t e := if_pos ⟨(mem_filter.1 hj).2, rfl⟩
        linarith [hB0 j e]
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
        refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg (hA0 j e) (hB0 j e)) (mem_univ j))
        have : B j e = pw u K s t e := if_pos rfl
        linarith [hA0 j e]
    next => exact sum_nonneg fun j _ => add_nonneg (hA0 j e) (hB0 j e)
  have hA (j : Fin l) : ∑ e, A j e ≤ 3 * ε := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
    by_cases hj1 : 1 ≤ j
    · have h2 := mul_le_mul_of_nonneg_left (h.label_le hK hK' hn hj1 (by omega) s t v.2) hN.le
      rw [mul_sum, ← mul_assoc, mul_div_cancel₀ _ hN.ne'] at h2
      refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) h2
      simp only [A, pw, hj1, true_and]
      split <;> split <;> simp
    · refine le_trans (le_of_eq (sum_eq_zero fun e _ => if_neg fun h3 => hj1 h3.1)) (by positivity)
  have hB (j : Fin l) : ∑ e, B j e ≤ 3 * (2 * ε) := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
    have h2 := mul_le_mul_of_nonneg_left (h.length_le hK hK' hn (by omega) s t v.2) hN.le
    rw [mul_sum, ← mul_assoc, mul_div_cancel₀ _ hN.ne'] at h2
    refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) h2
    simp only [B, pw]
    split <;> split <;> simp
  unfold infl
  refine (sum_le_sum fun e _ => key e).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ (9*ε) fun j _ => ?_).trans (le_of_eq ?_)
  · rw [sum_add_distrib]; linarith [hA j, hB j]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

end LargeTrees.Rows
