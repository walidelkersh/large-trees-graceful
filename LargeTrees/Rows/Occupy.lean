import LargeTrees.Rows.Centres
import LargeTrees.Rows.PathTile

/-!
# Occupation of labels, lengths and copies by paths

For good centres, the total weight of the paths from `s` to `t` that use a given label, length or copy at step `j` is
`3/(m+1)` times the weight of the shorter part of the path.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {K : ℕ → Fin (m+1) → C → ℝ}

/-- **Occupation of a label**, exactly. -/
theorem occ_lab (K : ℕ → Fin (m+1) → C → ℝ) (s : Fin (m+1)) {j n : ℕ} (t y : Fin (m+1)) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * (if lab u s e j = y then 1 else 0) else 0) =
      flow u K (dl s) j y * flow u (fun i => K (j+i)) (dl y) (n+1) t := by
  have h := step_sum (u:=u) K (fun x _ => if x = y then 1 else 0) s (j:=j) (n:=n) t
  rw [h, show n+1 = 1+n by ring, flow_add (fun i => K (j+i)) (dl y) 1 n,
    flow_sum (F:=flow u (fun i => K (j+i)) (dl y) 1), mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  have h1 : (fun i => K (j + (1 + i))) = fun i => K (j+1+i) := funext fun i => by rw [add_assoc]
  rw [h1, ← mul_assoc]
  congr 1
  show ∑ x, _ = _ * ∑ x, dl y x * ∑ c, _
  rw [sum_eq_single y (fun x _ hx => ?_) (fun h => absurd (mem_univ _) h),
    sum_eq_single y (fun x _ hx => by unfold dl; rw [if_neg hx, zero_mul]) (fun h => absurd (mem_univ _) h)]
  · simp [dl]
  · simp [hx]

variable {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ : ℝ} {b : ℕ → Finset (Fin (m+1))}

omit [Fintype C] in
theorem ker_nonneg (hθ : ∀ c, 0 ≤ θ c) (j : ℕ) (x : Fin (m+1)) (c : C) : 0 ≤ ker θ G u b j x c := by
  unfold ker; split; exact hθ c; exact le_rfl

omit [Fintype C] in
theorem ker_le (hθ : ∀ c, 0 ≤ θ c) (j : ℕ) (x : Fin (m+1)) (c : C) : ker θ G u b j x c ≤ if c ∈ G j then θ c else 0 := by
  unfold ker
  by_cases h : c ∈ G j
  · rw [if_pos h]; split; exact le_rfl; exact hθ c
  · rw [if_neg h, if_neg fun h' => h h'.1]

omit [Fintype C] in
theorem ker_full (hθ : ∀ c, 0 ≤ θ c) (j : ℕ) (x : Fin (m+1)) (c : C) : ker θ G u b j x c ≤ ker θ G u (allb m) j x c := by
  refine (ker_le hθ j x c).trans (le_of_eq ?_)
  simp [ker]

theorem dl_nonneg (s x : Fin (m+1)) : 0 ≤ dl s x := by unfold dl; split <;> norm_num

namespace Centres
variable (h : Centres u θ G L p l r ε c₀)
include h

/-- Walks of length at least `p` are spread, also in boxes and with fewer choices. -/
theorem spread (hK : ∀ j x c, 0 ≤ K j x c) {i n : ℕ} (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + n ≤ L)
    (hp : p ≤ n) (x y : Fin (m+1)) : flow u K (dl x) n y ≤ 3 / ((m+1 : ℕ) : ℝ) :=
  (flow_mono (K':=ker θ (fun j => G (i+j)) u (allb m)) hK (fun j x c => (hK' j x c).trans (le_of_eq (by simp [ker])))
    (dl_nonneg x) (fun _ => le_rfl) n y).trans (h.up i n hn hp x y)

/-- One reflection. -/
theorem first {k : Fin (m+1) → C → ℝ} {i : ℕ} (hi : i < L) (hk' : ∀ x c, k x c ≤ if c ∈ G i then θ c else 0)
    (x y : Fin (m+1)) : adv u k (dl x) y ≤ ε := by
  unfold adv dl
  rw [sum_eq_single x (fun z _ hz => by rw [if_neg hz, zero_mul]) (fun h => absurd (mem_univ _) h), if_pos rfl, one_mul]
  by_cases h1 : ∃ a : Fin (m+1), x.val + y.val = 2 * a.val
  · obtain ⟨a, ha⟩ := h1
    refine le_trans ?_ (h.pt i hi a)
    refine (sum_le_sum (g:=fun c => if c ∈ G i then (if u c = a then θ c else 0) else 0) fun c _ => ?_).trans (le_of_eq ?_)
    · dsimp only
      by_cases h2 : u c = a
      · rw [if_pos (by rw [h2]; exact ha), if_pos h2]
        exact hk' x c
      · rw [if_neg h2, if_neg fun h3 => h2 (Fin.ext (by omega)), ite_self]
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  · refine le_trans (le_of_eq (sum_eq_zero fun c _ => if_neg fun h2 => h1 ⟨u c, h2⟩)) ?_
    exact (sum_nonneg fun c _ => by split; exact h.nn c; exact le_rfl).trans (h.pt i hi 0)

theorem eps_nonneg {i : ℕ} (hi : i < L) : 0 ≤ ε :=
  (sum_nonneg fun c _ => by split; exact h.nn c; exact le_rfl).trans (h.pt i hi 0)

/-- Copies at a given distance from a label. -/
theorem at_dist {k : C → ℝ} {i : ℕ} (hi : i < L) (hk' : ∀ c, k c ≤ if c ∈ G i then θ c else 0)
    (x d : Fin (m+1)) : ∑ c, (if ok x (u c) then k c * (if dst x (u c) = d then 1 else 0) else 0) ≤ 2 * ε := by
  have h0 := h.eps_nonneg hi
  have key (n : ℕ) : ∑ c ∈ G i, (if (u c).val = n then θ c else 0) ≤ ε := by
    by_cases hn : n < m+1
    · refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (h.pt i hi ⟨n, hn⟩)
      simp only [Fin.ext_iff]
    · rw [sum_eq_zero fun c _ => if_neg (by have := (u c).2; omega)]; exact h0
  have h1 (c) : (if ok x (u c) then k c * (if dst x (u c) = d then 1 else 0) else 0) ≤
      if c ∈ G i then (if (u c).val = x.val + d.val then θ c else 0) + (if (u c).val = x.val - d.val then θ c else 0) else 0 := by
    have h2 : 0 ≤ if c ∈ G i then (if (u c).val = x.val + d.val then θ c else 0) + (if (u c).val = x.val - d.val then θ c else 0) else 0 := by
      have := h.nn c
      split
      · exact add_nonneg (by split; exact this; exact le_rfl) (by split; exact this; exact le_rfl)
      · exact le_rfl
    by_cases h3 : ok x (u c) ∧ dst x (u c) = d
    · rw [if_pos h3.1, if_pos h3.2, mul_one]
      refine (hk' c).trans ?_
      by_cases h4 : c ∈ G i
      · rw [if_pos h4, if_pos h4]
        have h5 : (((u c).val : ℤ) - x.val).natAbs = d.val := congrArg Fin.val h3.2
        have := h.nn c
        rcases Nat.lt_or_ge x.val (u c).val with h6 | h6
        · rw [if_pos (show (u c).val = x.val + d.val by omega)]
          have : 0 ≤ if (u c).val = x.val - d.val then θ c else 0 := by split; exact this; exact le_rfl
          linarith
        · rw [if_pos (show (u c).val = x.val - d.val by omega)]
          have : 0 ≤ if (u c).val = x.val + d.val then θ c else 0 := by split; exact this; exact le_rfl
          linarith
      · rw [if_neg h4, if_neg h4]
    · refine le_trans (le_of_eq ?_) h2
      by_cases h4 : ok x (u c)
      · rw [if_pos h4, if_neg fun h5 => h3 ⟨h4, h5⟩, mul_zero]
      · rw [if_neg h4]
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib]
  linarith [key (x.val + d.val), key (x.val - d.val)]

/-- Longer walks stay below `ε`. -/
theorem later (hK : ∀ j x c, 0 ≤ K j x c) {i n : ℕ} (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + n ≤ L)
    (h1 : 1 ≤ n) (x y : Fin (m+1)) : flow u K (dl x) n y ≤ ε := by
  obtain ⟨n, rfl⟩ : ∃ k, n = 1 + k := ⟨n-1, by omega⟩
  rw [flow_add]
  refine flow_le (θ:=θ) (G:=fun j => G (i+(1+j))) (l:=n) h.nn (fun j hj => (h.one _ (by omega)).le) (fun j => hK _) (fun j => hK' _)
    (flow_nonneg hK (dl_nonneg x) 1) (fun y => ?_) n le_rfl y
  exact h.first (i:=i+0) (by omega) (hK' 0) x y

theorem label_le (hK : ∀ j x c, 0 ≤ K j x c) {i j n : ℕ} (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + (j+1+n) ≤ L)
    (h1 : 1 ≤ j) (hp : p ≤ j ∨ p ≤ n) (s t y : Fin (m+1)) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then wtp u K s e * (if lab u s e j = y then 1 else 0) else 0) ≤
      3 / ((m+1 : ℕ) : ℝ) * ε := by
  rw [occ_lab]
  have hK2 : ∀ k x c, K (j+k) x c ≤ if c ∈ G (i+j+k) then θ c else 0 := fun k x c => by rw [add_assoc]; exact hK' _ x c
  have f1 := h.later hK hK' (by omega) h1 s y
  have f2 := h.later (K:=fun k => K (j+k)) (fun k => hK _) hK2 (n:=n+1) (by omega) (by omega) y t
  have g1 := flow_nonneg (u:=u) hK (dl_nonneg s) j y
  have g2 := flow_nonneg (u:=u) (K:=fun k => K (j+k)) (fun k => hK _) (dl_nonneg y) (n+1) t
  have he := h.eps_nonneg (i:=i) (by omega)
  have h3 : (0:ℝ) ≤ 3 / ((m+1 : ℕ) : ℝ) := by positivity
  rcases hp with hp | hp
  · exact mul_le_mul (h.spread hK hK' (by omega) hp s y) f2 g2 h3
  · rw [mul_comm (3 / _)]
    exact mul_le_mul f1 (h.spread (K:=fun k => K (j+k)) (fun k => hK _) hK2 (by omega) (by omega) y t) g2 he

theorem length_le (hK : ∀ j x c, 0 ≤ K j x c) {i j n : ℕ} (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + (j+1+n) ≤ L)
    (hp : p ≤ j ∨ p ≤ n) (s t d : Fin (m+1)) :
    ∑ e : Fin (j+1+n) → C, (if lab u s e (j+1+n) = t then
      wtp u K s e * (if dst (lab u s e j) (u (e ⟨j, by omega⟩)) = d then 1 else 0) else 0) ≤ 3 / ((m+1 : ℕ) : ℝ) * (2 * ε) := by
  have hK2 : ∀ k x c, K (j+1+k) x c ≤ if c ∈ G (i+(j+1)+k) then θ c else 0 := fun k x c => by rw [add_assoc i]; exact hK' _ x c
  have h3 : (0:ℝ) ≤ 3 / ((m+1 : ℕ) : ℝ) := by positivity
  have he := h.eps_nonneg (i:=i) (by omega)
  have hi (x c) : (0:ℝ) ≤ if dst x (u c) = d then 1 else 0 := by split <;> norm_num
  have hs1 : ∑ x, dl s x = 1 := by simp [dl]
  rcases hp with hp | hp
  · refine (load_back (Φ:=fun x c => if dst x (u c) = d then 1 else 0) hK hi s (fun x => h.spread hK hK' (by omega) hp s x)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h3
    calc _ ≤ ∑ y, 2 * ε * flow u (fun k => K (j+1+k)) (dl y) n t := sum_le_sum fun y _ => by
          refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq (sum_congr rfl fun c _ => ?_))
            (h.at_dist (i:=i+j) (k:=fun c => K j (nxt y (u c)) c) (by omega) (fun c => hK' _ _ _) y d))
            (flow_nonneg (fun k => hK _) (dl_nonneg y) n t)
          by_cases h4 : ok y (u c)
          · rw [if_pos h4, if_pos h4]
            have h5 := nxt_iff.1 ⟨h4, rfl⟩
            have h6 : dst (nxt y (u c)) (u c) = dst y (u c) := Fin.ext (by simp only [dst]; omega)
            rw [h6]
          · rw [if_neg h4, if_neg h4]
      _ ≤ 2 * ε * 1 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (flow_from_all (θ:=θ) (G:=fun k => G (i+(j+1)+k)) h.nn (l:=n)
            (fun k hk => (h.one _ (by omega)).le) (fun k => hK _) hK2 n le_rfl t) (by positivity)
      _ = 2 * ε := mul_one _
  · refine (load_front (Φ:=fun x c => if dst x (u c) = d then 1 else 0) hK hi s
      (fun y => h.spread (K:=fun k => K (j+1+k)) (fun k => hK _) hK2 (by omega) hp y t)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h3
    calc _ ≤ ∑ x, flow u K (dl s) j x * (2 * ε) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (h.at_dist (i:=i+j) (k:=fun c => K j x c) (by omega) (fun c => hK' _ _ _) x d)
            (flow_nonneg hK (dl_nonneg s) j x)
      _ ≤ 1 * (2 * ε) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right ((flow_total (θ:=θ) (G:=fun k => G (i+k)) h.nn (l:=j)
            (fun k hk => (h.one _ (by omega)).le) hK hK' (dl_nonneg s) j le_rfl).trans_eq hs1) (by positivity)
      _ = 2 * ε := one_mul _
end Centres
end LargeTrees.Rows
