import LargeTrees.Rows.Loss

/-!
# Use of one object by many paths

Paths start at labels `s` with weights `F s` and end anywhere. If one step from `F` puts at most `β` on every label and every
length, then all later labels and lengths are used at most `β` and `2β`, whatever the paths do.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {K : ℕ → Fin (m+1) → C → ℝ} {θ : C → ℝ} {G : ℕ → Finset C}
  {Φ : Fin (m+1) → C → ℝ}

theorem sum_dl (s : Fin (m+1)) : ∑ x, dl s x = 1 := by simp [dl]

/-- A step quantity over all paths from `s`. -/
theorem wtp_step (hθ : ∀ c, 0 ≤ θ c) (hK : ∀ j x c, 0 ≤ K j x c) (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0)
    (hΦ : ∀ x c, 0 ≤ Φ x c) (s : Fin (m+1)) {j n : ℕ} (h1 : ∀ k < j+1+n, ∑ c ∈ G k, θ c ≤ 1) :
    ∑ e : Fin (j+1+n) → C, wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) ≤
      ∑ x, flow u K (dl s) j x * ∑ c, if ok x (u c) then K j x c * Φ x c else 0 := by
  have h2 : ∑ e : Fin (j+1+n) → C, wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) =
      ∑ t, ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  rw [h2, sum_congr rfl fun t _ => step_sum K Φ s t, sum_comm]
  have hk (x c) : 0 ≤ K j x c * Φ x c := mul_nonneg (hK j x c) (hΦ x c)
  have hF := flow_nonneg (u:=u) hK (dl_nonneg s) j
  rw [← sum_adv (fun x c => K j x c * Φ x c) (flow u K (dl s) j)]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right ?_ ?_
  · exact sum_nonneg fun x _ => mul_nonneg (hF x) (sum_nonneg fun c _ => by split; exact hk x c; exact le_rfl)
  · exact (flow_total (θ:=θ) (G:=fun k => G (j+1+k)) hθ (l:=n) (fun k hk => h1 _ (by omega)) (fun k => hK _) (fun k => hK' _)
      (dl_nonneg y) n le_rfl).trans_eq (sum_dl y)

/-- At most two labels at a given distance. -/
theorem sum_dst_le {F : Fin (m+1) → ℝ} {β : ℝ} (hF : ∀ x, 0 ≤ F x) (hβ : ∀ x, F x ≤ β) (a v : Fin (m+1)) :
    ∑ x, F x * (if dst x a = v then 1 else 0) ≤ 2 * β := by
  have h0 : 0 ≤ β := (hF 0).trans (hβ 0)
  have key (n : ℕ) : ∑ x : Fin (m+1), (if x.val = n then β else 0) ≤ β := by
    by_cases hn : n < m+1
    · rw [sum_eq_single (⟨n, hn⟩ : Fin (m+1)) (fun x _ hx => if_neg fun h => hx (Fin.ext h)) (fun h => absurd (mem_univ _) h), if_pos rfl]
    · rw [sum_eq_zero fun x _ => if_neg (by have := x.2; omega)]; exact h0
  calc _ ≤ ∑ x : Fin (m+1), ((if x.val = a.val + v.val then β else 0) + if x.val = a.val - v.val then β else 0) := by
        refine sum_le_sum fun x _ => ?_
        have g1 : 0 ≤ if x.val = a.val + v.val then β else 0 := by split; exact h0; exact le_rfl
        have g2 : 0 ≤ if x.val = a.val - v.val then β else 0 := by split; exact h0; exact le_rfl
        by_cases h : dst x a = v
        · rw [if_pos h, mul_one]
          have h1 : ((a.val : ℤ) - x.val).natAbs = v.val := congrArg Fin.val h
          have := hβ x
          rcases Nat.lt_or_ge a.val x.val with h2 | h2
          · rw [if_pos (show x.val = a.val + v.val by omega)] at g1 ⊢; linarith
          · rw [if_pos (show x.val = a.val - v.val by omega)] at g2 ⊢; linarith
        · rw [if_neg h, mul_zero]; linarith
    _ ≤ 2 * β := by rw [sum_add_distrib]; linarith [key (a.val + v.val), key (a.val - v.val)]

/-- Starting weights whose first step is spread. -/
structure Starts (u : C → Fin (m+1)) (K : ℕ → Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) (M β : ℝ) : Prop where
  nn : ∀ x, 0 ≤ F x
  tot : ∑ x, F x ≤ M
  toLab : ∀ y, adv u (K 0) F y ≤ β
  toLen : ∀ d, ∑ x, F x * ∑ c, (if ok x (u c) then K 0 x c * (if dst x (u c) = d then 1 else 0) else 0) ≤ 2 * β

variable {F : Fin (m+1) → ℝ} {M β t₀ : ℝ} {l : ℕ}

section
variable (h : Starts u K F M β) (hθ : ∀ c, 0 ≤ θ c) (hK : ∀ j x c, 0 ≤ K j x c) (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0)
  (h1 : ∀ k < l, ∑ c ∈ G k, θ c ≤ 1)
include h hθ hK hK' h1

omit hθ hK' h1 in
theorem Starts.beta : 0 ≤ β := (sum_nonneg fun x _ => mul_nonneg (h.nn x) (sum_nonneg fun c _ => by
  split; exact hK 0 x c; exact le_rfl)).trans (h.toLab 0)

/-- Flows from spread starts stay spread. -/
theorem Starts.flow_le {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ l) (y : Fin (m+1)) : flow u K F j y ≤ β := by
  obtain ⟨j, rfl⟩ : ∃ k, j = 1 + k := ⟨j-1, by omega⟩
  rw [flow_add]
  exact Rows.flow_le (θ:=θ) (G:=fun k => G (1+k)) (l:=j) hθ (fun k hk => h1 _ (by omega)) (fun k => hK _) (fun k => hK' _)
    (flow_nonneg hK h.nn 1) h.toLab j le_rfl y

theorem Starts.step (hΦ : ∀ x c, 0 ≤ Φ x c) {j : ℕ} (hj : j < l) :
    ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * Φ (lab u s e j) (e ⟨j, hj⟩) ≤
      ∑ x, flow u K F j x * ∑ c, if ok x (u c) then K j x c * Φ x c else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
  refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (wtp_step hθ hK hK' hΦ s h1) (h.nn s)).trans (le_of_eq ?_)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [Rows.flow_sum (F:=F), sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- **Use of a label.** -/
theorem Starts.use_lab {j : ℕ} (hj1 : 1 ≤ j) (hj : j < l) (v : Fin (m+1)) :
    ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * (if lab u s e j = v then 1 else 0) ≤ β := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
  have h2 := h.step hθ hK hK' h1 (Φ:=fun x c => if nxt x (u c) = v then 1 else 0) (fun x c => by dsimp only; split <;> norm_num) (j:=j) (by omega)
  simp only [lab_next _ (show j < l by omega)]
  refine h2.trans (le_trans (le_of_eq ?_) (h.flow_le hθ hK hK' h1 (j:=j+1) (by omega) (by omega) v))
  change _ = adv u (K j) (flow u K F j) v
  unfold adv
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine sum_congr rfl fun c _ => ?_
  by_cases h3 : x.val + v.val = 2 * (u c).val
  · obtain ⟨h4, h5⟩ := nxt_iff.2 h3
    rw [if_pos h3, if_pos h4, if_pos h5, mul_one]
  · rw [if_neg h3]
    by_cases h4 : ok x (u c)
    · rw [if_pos h4, if_neg fun h5 => h3 (nxt_iff.1 ⟨h4, h5⟩), mul_zero]
    · rw [if_neg h4]

/-- **Use of a length.** -/
theorem Starts.use_len {j : ℕ} (hj : j < l) (v : Fin (m+1)) :
    ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * (if dst (lab u s e j) (u (e ⟨j, hj⟩)) = v then 1 else 0) ≤ 2 * β := by
  have h2 := h.step hθ hK hK' h1 (Φ:=fun x c => if dst x (u c) = v then 1 else 0) (fun x c => by dsimp only; split <;> norm_num) hj
  refine h2.trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact h.toLen v
  have hF := flow_nonneg (u:=u) hK h.nn j
  calc _ ≤ ∑ x, ∑ c, (if c ∈ G j then θ c else 0) * (flow u K F j x * (if dst x (u c) = v then 1 else 0)) := by
        refine sum_le_sum fun x _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun c _ => ?_
        have h3 := hK' j x c
        have h4 : 0 ≤ if c ∈ G j then θ c else 0 := (hK j x c).trans h3
        have h5 : (0:ℝ) ≤ if dst x (u c) = v then 1 else 0 := by split <;> norm_num
        split
        · rw [show flow u K F j x * (K j x c * if dst x (u c) = v then 1 else 0) = K j x c * (flow u K F j x * if dst x (u c) = v then 1 else 0) by ring]
          exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (hF x) h5)
        · rw [mul_zero]; exact mul_nonneg h4 (mul_nonneg (hF x) h5)
    _ = ∑ c, (if c ∈ G j then θ c else 0) * ∑ x, flow u K F j x * (if dst x (u c) = v then 1 else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun c _ => by rw [mul_sum]
    _ ≤ ∑ c, (if c ∈ G j then θ c else 0) * (2 * β) := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (sum_dst_le hF (h.flow_le hθ hK hK' h1 hj1 hj.le) (u c) v) (by split; exact hθ c; exact le_rfl)
    _ ≤ 1 * (2 * β) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith [h.beta hK])
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        exact h1 j hj
    _ = 2 * β := one_mul _

/-- **Use of a copy.** -/
theorem Starts.use_copy (ht : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀) {j : ℕ} (hj : j < l) (c' : C) :
    ∑ s, F s * ∑ e : Fin l → C, wtp u K s e * (if e ⟨j, hj⟩ = c' then 1 else 0) ≤ M * t₀ := by
  refine (h.step hθ hK hK' h1 (Φ:=fun _ c => if c = c' then 1 else 0) (fun x c => by dsimp only; split <;> norm_num) hj).trans ?_
  have hF := flow_nonneg (u:=u) hK h.nn j
  calc _ ≤ ∑ x, flow u K F j x * t₀ := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hF x)
        rw [sum_eq_single c' (fun c _ hc => by rw [if_neg hc, mul_zero, ite_self]) (fun h => absurd (mem_univ _) h), if_pos rfl, mul_one]
        split
        · refine (hK' j x c').trans ?_
          split; exact ht c'; exact ht0
        · exact ht0
    _ ≤ M * t₀ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((flow_total (θ:=θ) (G:=G) hθ (l:=j) (fun k hk => h1 _ (by omega)) hK hK' h.nn j le_rfl).trans h.tot) ht0

end

end LargeTrees.Rows
