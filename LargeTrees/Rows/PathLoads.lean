import LargeTrees.Rows.Paths

/-!
# Loads of path laws

A nonnegative quantity `Φ` attached to step `j` of a path. If the rest of the path has end weights at most `B`, its
total over paths from `s` to `t` is at most `B` times its mean over the first `j+1` steps (`load_front`); if the first
`j` steps have weights at most `B`, the same holds from the other end (`load_back`).
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {K : ℕ → Fin (m+1) → C → ℝ} {k : Fin (m+1) → C → ℝ}
  {F : Fin (m+1) → ℝ} {Φ : Fin (m+1) → C → ℝ} {B : ℝ}

omit [Fintype C] in
theorem wtp_nonneg (hK : ∀ j x c, 0 ≤ K j x c) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : 0 ≤ wtp u K s e :=
  prod_nonneg fun j _ => by split; exact hK _ _ _; exact le_rfl

omit [Fintype C] in
/-- Changing one kernel multiplies the weight of a path by the value at that step. -/
theorem wtp_update (K : ℕ → Fin (m+1) → C → ℝ) (Φ : Fin (m+1) → C → ℝ) (s : Fin (m+1)) {l j : ℕ} (hj : j < l) (e : Fin l → C) :
    wtp u (update K j fun x c => K j x c * Φ x c) s e = wtp u K s e * Φ (lab u s e j) (e ⟨j, hj⟩) := by
  have h : wtp u (update K j fun x c => K j x c * Φ x c) s e =
      ∏ i : Fin l, ((if ok (lab u s e i) (u (e i)) then K i (lab u s e i) (e i) else 0) *
        if i = ⟨j, hj⟩ then Φ (lab u s e i) (e i) else 1) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨j, hj⟩
    · subst hi
      simp only [update_self, if_true]
      split
      · rfl
      · rw [zero_mul]
    · have h1 : i.val ≠ j := fun h => hi (Fin.ext h)
      rw [update_of_ne h1, if_neg hi, mul_one]
  rw [h, prod_mul_distrib, prod_ite_eq' univ (⟨j, hj⟩ : Fin l), if_pos (mem_univ _)]
  rfl

theorem flow_congr {K' : ℕ → Fin (m+1) → C → ℝ} (n : ℕ) (h : ∀ i < n, K i = K' i) : flow u K F n = flow u K' F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show adv u (K n) (flow u K F n) = adv u (K' n) (flow u K' F n)
    rw [ih fun i hi => h i (by omega), h n (by omega)]

/-- A step quantity splits a sum over paths. -/
theorem step_sum (K : ℕ → Fin (m+1) → C → ℝ) (Φ : Fin (m+1) → C → ℝ) (s : Fin (m+1)) {j n : ℕ} (t : Fin (m+1)) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) else 0) =
      ∑ y, adv u (fun x c => K j x c * Φ x c) (flow u K (dl s) j) y * flow u (fun i => K (j+1+i)) (dl y) n t := by
  have h := path_sum (u:=u) (update K j fun x c => K j x c * Φ x c) s (j+1+n) t
  simp only [wtp_update K Φ s (show j < j+1+n by omega)] at h
  rw [h, flow_add, flow_sum]
  have h1 : flow u (update K j fun x c => K j x c * Φ x c) (dl s) (j+1) =
      adv u (fun x c => K j x c * Φ x c) (flow u K (dl s) j) := by
    show adv u (update K j _ j) (flow u _ (dl s) j) = _
    rw [update_self, flow_congr j fun i hi => update_of_ne (by omega) _ _]
  have h2 : (fun i => update K j (fun x c => K j x c * Φ x c) (j+1+i)) = fun i => K (j+1+i) :=
    funext fun i => update_of_ne (by omega) _ _
  rw [h1, h2]

theorem sum_adv (k : Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) :
    ∑ y, adv u k F y = ∑ x, F x * ∑ c, if ok x (u c) then k x c else 0 := by
  unfold adv
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  by_cases h : ok x (u c)
  · rw [if_pos h, sum_eq_single (nxt x (u c)) (fun y _ hy => if_neg fun h1 => hy (nxt_iff.2 h1).2.symm)
      (fun h => absurd (mem_univ _) h), if_pos (nxt_iff.1 ⟨h, rfl⟩)]
  · rw [if_neg h]
    exact sum_eq_zero fun y _ => if_neg fun h1 => h (nxt_iff.2 h1).1

/-- **Load from the front.** -/
theorem load_front (hK : ∀ j x c, 0 ≤ K j x c) (hΦ : ∀ x c, 0 ≤ Φ x c) (s : Fin (m+1)) {j n : ℕ} {t : Fin (m+1)}
    (hB : ∀ y, flow u (fun i => K (j+1+i)) (dl y) n t ≤ B) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) else 0) ≤
      B * ∑ x, flow u K (dl s) j x * ∑ c, if ok x (u c) then K j x c * Φ x c else 0 := by
  have hd (x : Fin (m+1)) : 0 ≤ dl s x := by unfold dl; split <;> norm_num
  rw [step_sum, ← sum_adv, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hB y) (adv_nonneg (fun x c => mul_nonneg (hK _ _ _) (hΦ _ _)) (flow_nonneg hK hd j) y)

/-- **Load from the back.** -/
theorem load_back (hK : ∀ j x c, 0 ≤ K j x c) (hΦ : ∀ x c, 0 ≤ Φ x c) (s : Fin (m+1)) {j n : ℕ} {t : Fin (m+1)}
    (hB : ∀ x, flow u K (dl s) j x ≤ B) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * Φ (lab u s e j) (e ⟨j, by omega⟩) else 0) ≤
      B * ∑ y, (∑ c, if ok y (u c) then K j (nxt y (u c)) c * Φ (nxt y (u c)) c else 0) *
        flow u (fun i => K (j+1+i)) (dl y) n t := by
  have hd (z x : Fin (m+1)) : 0 ≤ dl z x := by unfold dl; split <;> norm_num
  have hk (x c) : 0 ≤ K j x c * Φ x c := mul_nonneg (hK _ _ _) (hΦ _ _)
  rw [step_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (flow_nonneg (fun i => hK _) (hd y) n t)
  unfold adv
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hB x)
    (sum_nonneg fun c _ => by split; exact hk x c; exact le_rfl)).trans_eq ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  by_cases h : ok y (u c)
  · have h1 := nxt_iff.1 ⟨h, rfl⟩
    rw [if_pos h, sum_eq_single (nxt y (u c)) (fun x _ hx => if_neg fun h2 => hx (Fin.ext (by omega)))
      (fun h => absurd (mem_univ _) h), if_pos (by omega)]
  · rw [if_neg h]
    refine sum_eq_zero fun x _ => if_neg fun h1 => h ?_
    unfold ok
    have := x.2
    omega

/-! ### Sup norms and sums -/

/-- A step with kernel sums at most one keeps upper bounds. -/
theorem adv_le {θ : C → ℝ} {G : Finset C} (hθ : ∀ c, 0 ≤ θ c) (h1 : ∑ c ∈ G, θ c ≤ 1) (hk : ∀ x c, 0 ≤ k x c)
    (hk' : ∀ x c, k x c ≤ if c ∈ G then θ c else 0) (hF : ∀ x, 0 ≤ F x) (hB : ∀ x, F x ≤ B) (y : Fin (m+1)) : adv u k F y ≤ B := by
  have hB0 : 0 ≤ B := (hF y).trans (hB y)
  unfold adv
  simp only [mul_sum]
  rw [sum_comm]
  have h (c : C) : ∑ x, F x * (if x.val + y.val = 2 * (u c).val then k x c else 0) ≤ if c ∈ G then B * θ c else 0 := by
    have h0 : 0 ≤ if c ∈ G then θ c else 0 := by split; exact hθ c; exact le_rfl
    have h2 : (if c ∈ G then B * θ c else 0) = B * if c ∈ G then θ c else 0 := by split; rfl; rw [mul_zero]
    rw [h2]
    by_cases h3 : ∃ x : Fin (m+1), x.val + y.val = 2 * (u c).val
    · obtain ⟨x, hx⟩ := h3
      rw [sum_eq_single x (fun z _ hz => by rw [if_neg fun h => hz (Fin.ext (by omega)), mul_zero])
        (fun h => absurd (mem_univ _) h), if_pos hx]
      exact mul_le_mul (hB x) (hk' x c) (hk x c) hB0
    · rw [sum_eq_zero fun x _ => by rw [if_neg fun hx => h3 ⟨x, hx⟩, mul_zero]]
      exact mul_nonneg hB0 h0
  refine (sum_le_sum fun c _ => h c).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  exact mul_le_of_le_one_right hB0 h1

theorem flow_le {θ : C → ℝ} {G : ℕ → Finset C} (hθ : ∀ c, 0 ≤ θ c) {l : ℕ} (h1 : ∀ j < l, ∑ c ∈ G j, θ c ≤ 1) (hK : ∀ j x c, 0 ≤ K j x c)
    (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0) (hF : ∀ x, 0 ≤ F x) (hB : ∀ x, F x ≤ B) :
    ∀ j ≤ l, ∀ y, flow u K F j y ≤ B := by
  intro j
  induction j with
  | zero => exact fun _ => hB
  | succ j ih => exact fun hj => adv_le hθ (h1 j hj) (hK j) (hK' j) (flow_nonneg hK hF j) (ih (by omega))

theorem flow_total {θ : C → ℝ} {G : ℕ → Finset C} (hθ : ∀ c, 0 ≤ θ c) {l : ℕ} (h1 : ∀ j < l, ∑ c ∈ G j, θ c ≤ 1) (hK : ∀ j x c, 0 ≤ K j x c)
    (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0) (hF : ∀ x, 0 ≤ F x) : ∀ j ≤ l, ∑ y, flow u K F j y ≤ ∑ x, F x := by
  intro j
  induction j with
  | zero => exact fun _ => le_rfl
  | succ j ih =>
    intro hj
    refine le_trans ?_ (ih (by omega))
    show ∑ y, adv u (K j) (flow u K F j) y ≤ _
    rw [sum_adv]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (flow_nonneg hK hF j x) (le_trans (sum_le_sum fun c _ => ?_)
      (le_trans (le_of_eq ?_) (h1 j hj)) (b:=∑ c, if c ∈ G j then θ c else 0))
    · split
      · exact hK' j x c
      · split; exact hθ c; exact le_rfl
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Weight reaching `y` from all starting labels together is at most one. -/
theorem flow_from_all {θ : C → ℝ} {G : ℕ → Finset C} (hθ : ∀ c, 0 ≤ θ c) {l : ℕ} (h1 : ∀ j < l, ∑ c ∈ G j, θ c ≤ 1)
    (hK : ∀ j x c, 0 ≤ K j x c) (hK' : ∀ j x c, K j x c ≤ if c ∈ G j then θ c else 0) (j : ℕ) (hj : j ≤ l) (y : Fin (m+1)) :
    ∑ x, flow u K (dl x) j y ≤ 1 := by
  have h := flow_le (u:=u) (F:=fun _ => 1) (B:=1) hθ h1 hK hK' (fun _ => zero_le_one) (fun _ => le_rfl) j hj y
  rw [flow_sum] at h
  simpa only [one_mul] using h

end LargeTrees.Rows
