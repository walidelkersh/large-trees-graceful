import LargeTrees.Rows.ColourPaths

/-!
# Deletions cost little path weight

Some labels, lengths and copies are no longer available. If from every available label only a small weight of copies
leads to something unavailable, then only a small weight of paths between two available labels is lost: look at the first
bad step from the front, or at the last one from the back.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {K : ℕ → Fin (m+1) → C → ℝ}
  {Av Al : Fin (m+1) → Prop} {Uc : C → Prop}

/-- The step from `x` through the copy `c` meets something unavailable. -/
def Stop (u : C → Fin (m+1)) (Av Al : Fin (m+1) → Prop) (Uc : C → Prop) (x : Fin (m+1)) (c : C) : Prop :=
  ¬ Av (nxt x (u c)) ∨ ¬ Al (dst x (u c)) ∨ Uc c

/-- Everything inside the path is available. -/
structure Free (u : C → Fin (m+1)) (Av Al : Fin (m+1) → Prop) (Uc : C → Prop) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : Prop where
  lab : ∀ j, 1 ≤ j → j < l → Av (Rows.lab u s e j)
  len : ∀ j : Fin l, Al (dst (Rows.lab u s e j) (u (e j)))
  copy : ∀ j : Fin l, ¬ Uc (e j)

theorem nxt_nxt {x a : Fin (m+1)} (h : ok x a) : ok (nxt x a) a ∧ nxt (nxt x a) a = x := by
  have h1 := nxt_iff.1 ⟨h, rfl⟩
  exact nxt_iff.2 (by omega)

theorem dst_nxt {x a : Fin (m+1)} (h : ok x a) : dst (nxt x a) a = dst x a := by
  have h1 := nxt_iff.1 ⟨h, rfl⟩
  exact Fin.ext (by simp only [dst]; omega)

omit [Fintype C] in
theorem lab_next (s : Fin (m+1)) {l j : ℕ} (hj : j < l) (e : Fin l → C) : lab u s e (j+1) = nxt (lab u s e j) (u (e ⟨j, hj⟩)) := by
  rw [lab, dif_pos hj]

omit [Fintype C] in
/-- A path that is not free has a bad step far from one of its ends. -/
theorem bad_step {s : Fin (m+1)} {l p : ℕ} (hl : 2*p ≤ l) {e : Fin l → C} (ho : ∀ j : Fin l, ok (lab u s e j) (u (e j)))
    (hs : Av s) (ht : Av (lab u s e l)) (hf : ¬ Free u Av Al Uc s e) :
    ∃ j : Fin l, (p ≤ l - j - 1 ∧ Av (lab u s e j) ∧ Stop u Av Al Uc (lab u s e j) (e j)) ∨
      (p ≤ j ∧ Av (lab u s e (j+1)) ∧ Stop u Av Al Uc (lab u s e (j+1)) (e j)) := by
  let S₁ := univ.filter fun j : Fin l => Stop u Av Al Uc (lab u s e j) (e j)
  let S₂ := univ.filter fun j : Fin l => Stop u Av Al Uc (lab u s e (j+1)) (e j)
  have hback (j : Fin l) : Stop u Av Al Uc (lab u s e (j+1)) (e j) ↔
      ¬ Av (lab u s e j) ∨ ¬ Al (dst (lab u s e j) (u (e j))) ∨ Uc (e j) := by
    rw [lab_next s j.2 e]
    unfold Stop
    rw [(nxt_nxt (ho j)).2, dst_nxt (ho j)]
  have h1 : S₁.Nonempty := by
    refine Classical.byContradiction fun h => hf ?_
    have h2 (j : Fin l) : ¬ Stop u Av Al Uc (lab u s e j) (e j) := fun h3 => h ⟨j, mem_filter.2 ⟨mem_univ _, h3⟩⟩
    refine ⟨fun j hj1 hj2 => ?_, fun j => ?_, fun j h3 => h2 j (.inr (.inr h3))⟩
    · obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      rw [lab_next s (show j < l by omega) e]
      exact Classical.byContradiction fun h3 => h2 ⟨j, by omega⟩ (.inl h3)
    · exact Classical.byContradiction fun h3 => h2 j (.inr (.inl h3))
  by_cases h2 : (S₁.min' h1).val + p < l
  · refine ⟨S₁.min' h1, .inl ⟨by omega, ?_, (mem_filter.1 (S₁.min'_mem h1)).2⟩⟩
    rcases Nat.eq_zero_or_pos (S₁.min' h1).val with h3 | h3
    · rw [h3]; exact hs
    · obtain ⟨k, hk⟩ : ∃ k, (S₁.min' h1).val = k+1 := ⟨(S₁.min' h1).val-1, by omega⟩
      have hkl : k < l := by omega
      rw [hk, lab_next s hkl e]
      refine Classical.byContradiction fun h4 => ?_
      have h5 := S₁.min'_le ⟨k, hkl⟩ (mem_filter.2 ⟨mem_univ _, .inl h4⟩)
      have h6 : (S₁.min' h1).val ≤ k := h5
      omega
  · have h3 : ∃ j ∈ S₂, p ≤ j.val := by
      have h4 := (mem_filter.1 (S₁.min'_mem h1)).2
      have h5 := (S₁.min' h1).2
      by_cases h6 : ¬ Al (dst (lab u s e (S₁.min' h1)) (u (e (S₁.min' h1)))) ∨ Uc (e (S₁.min' h1))
      · exact ⟨_, mem_filter.2 ⟨mem_univ _, (hback _).2 (.inr h6)⟩, by omega⟩
      · have h7 := h4.resolve_right h6
        rw [← lab_next s h5 e] at h7
        have h8 : (S₁.min' h1).val + 1 < l := by
          rcases Nat.lt_or_ge ((S₁.min' h1).val + 1) l with h8 | h8
          · exact h8
          · rw [show (S₁.min' h1).val + 1 = l by omega] at h7; exact absurd ht h7
        exact ⟨⟨_, h8⟩, mem_filter.2 ⟨mem_univ _, (hback _).2 (.inl h7)⟩, by simp only; omega⟩
    obtain ⟨j, hj, hpj⟩ := h3
    have h4 : j ≤ S₂.max' ⟨j, hj⟩ := S₂.le_max' j hj
    have h5 : j.val ≤ (S₂.max' ⟨j, hj⟩).val := h4
    refine ⟨S₂.max' ⟨j, hj⟩, .inr ⟨by omega, ?_, (mem_filter.1 (S₂.max'_mem _)).2⟩⟩
    rcases Nat.lt_or_ge ((S₂.max' ⟨j, hj⟩).val + 1) l with h6 | h6
    · refine Classical.byContradiction fun h7 => ?_
      have h8 := S₂.le_max' ⟨_, h6⟩ (mem_filter.2 ⟨mem_univ _, (hback _).2 (.inl h7)⟩)
      have h9 : (S₂.max' ⟨j, hj⟩).val + 1 ≤ (S₂.max' ⟨j, hj⟩).val := h8
      omega
    · have h7 := (S₂.max' ⟨j, hj⟩).2
      rw [show (S₂.max' ⟨j, hj⟩).val + 1 = l by omega]
      exact ht

variable {θ : C → ℝ} {G : ℕ → Finset C} {L p l₀ r : ℕ} {ε c₀ τ : ℝ} {Dm : Fin (m+1) → Prop}

/-- **Loss by deletions.** Dm: labels at which the test for one step is known. -/
theorem Centres.loss (h : Centres u θ G L p l₀ r ε c₀) (hK : ∀ j x c, 0 ≤ K j x c) {i l : ℕ}
    (hK' : ∀ j x c, K j x c ≤ if c ∈ G (i+j) then θ c else 0) (hn : i + l ≤ L) (hl : 2*p ≤ l) (hτ : 0 ≤ τ)
    (hT : ∀ x, Dm x → ∀ j < l, ∑ c, (if c ∈ G (i+j) ∧ ok x (u c) ∧ Stop u Av Al Uc x c then θ c else 0) ≤ τ)
    {s t : Fin (m+1)} (hs : Av s) (ht : Av t) (hs' : Dm s) (ht' : Dm t) :
    ∑ e : Fin l → C, (if (∀ j, 1 ≤ j → j < l → Av (lab u s e j) → Dm (lab u s e j)) ∧ ¬ Free u Av Al Uc s e then pw u K s t e else 0) ≤
      l * (6 * τ) := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have h3 : (0:ℝ) ≤ 3 / ((m+1 : ℕ) : ℝ) := by positivity
  let Φ (x : Fin (m+1)) (c : C) : ℝ := if Dm x ∧ Stop u Av Al Uc x c then 1 else 0
  have hΦ (x c) : 0 ≤ Φ x c := by simp only [Φ]; split <;> norm_num
  let A (j : Fin l) (e : Fin l → C) : ℝ := if p ≤ l - j - 1 ∧ Dm (lab u s e j) ∧ Stop u Av Al Uc (lab u s e j) (e j) then pw u K s t e else 0
  let B (j : Fin l) (e : Fin l → C) : ℝ := if p ≤ j ∧ Dm (lab u s e (j+1)) ∧ Stop u Av Al Uc (lab u s e (j+1)) (e j) then pw u K s t e else 0
  have hA0 (j e) : 0 ≤ A j e := by simp only [A]; split; exact pw_nonneg hK s t e; exact le_rfl
  have hB0 (j e) : 0 ≤ B j e := by simp only [B]; split; exact pw_nonneg hK s t e; exact le_rfl
  have key (e : Fin l → C) : (if (∀ j, 1 ≤ j → j < l → Av (lab u s e j) → Dm (lab u s e j)) ∧ ¬ Free u Av Al Uc s e
      then pw u K s t e else 0) ≤ ∑ j, (A j e + B j e) := by
    have h0 : 0 ≤ ∑ j, (A j e + B j e) := sum_nonneg fun j _ => add_nonneg (hA0 j e) (hB0 j e)
    split
    next hf =>
      obtain ⟨hd, hf⟩ := hf
      by_cases he : pw u K s t e = 0
      · rw [he]; exact h0
      obtain ⟨h4, h5⟩ := pw_ne he
      obtain ⟨j, hj⟩ := bad_step hl (fun j => (h5 j).1) hs (by rw [h4]; exact ht) hf
      refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg (hA0 j e) (hB0 j e)) (mem_univ j))
      rcases hj with hj | hj
      · have h6 : Dm (lab u s e j) := by
          rcases Nat.eq_zero_or_pos j.val with h7 | h7
          · rw [h7]; exact hs'
          · exact hd j h7 j.2 hj.2.1
        have : A j e = pw u K s t e := if_pos ⟨hj.1, h6, hj.2.2⟩
        linarith [hB0 j e]
      · have h6 : Dm (lab u s e (j+1)) := by
          rcases Nat.lt_or_ge (j.val+1) l with h7 | h7
          · exact hd _ (by omega) h7 hj.2.1
          · have := j.2
            rw [show j.val+1 = l by omega, h4]; exact ht'
        have : B j e = pw u K s t e := if_pos ⟨hj.1, h6, hj.2.2⟩
        linarith [hA0 j e]
    next => exact h0
  -- one step
  have one (x : Fin (m+1)) (j : ℕ) (hj : j < l) (k : C → ℝ) (hk : ∀ c, k c ≤ if c ∈ G (i+j) then θ c else 0) :
      ∑ c, (if ok x (u c) then k c * Φ x c else 0) ≤ τ := by
    by_cases hx : Dm x
    · refine (sum_le_sum fun c _ => ?_).trans (hT x hx j hj)
      by_cases h4 : ok x (u c)
      · rw [if_pos h4]
        by_cases h5 : Stop u Av Al Uc x c
        · simp only [Φ, h4, h5, hx, and_true, if_true, mul_one]
          exact hk c
        · simp [Φ, h5]
      · simp [h4]
    · rw [sum_eq_zero fun c _ => by simp [Φ, hx]]; exact hτ
  have hA (j : Fin l) : ∑ e, A j e ≤ 3 * τ := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
    by_cases hp : p ≤ n
    · have hK2 : ∀ k x c, K (j+1+k) x c ≤ if c ∈ G (i+(j+1)+k) then θ c else 0 := fun k x c => by rw [add_assoc i]; exact hK' _ x c
      have h4 := load_front (Φ:=Φ) hK hΦ s
        (fun y => h.spread (K:=fun k => K (j+1+k)) (fun k => hK _) hK2 (by omega) hp y t)
      have h5 : ∑ x, flow u K (dl s) j x * ∑ c, (if ok x (u c) then K j x c * Φ x c else 0) ≤ τ := by
        calc _ ≤ ∑ x, flow u K (dl s) j x * τ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (one x j (by omega) _ (hK' j x)) (flow_nonneg hK (dl_nonneg s) j x)
          _ ≤ 1 * τ := by
              rw [← sum_mul]
              refine mul_le_mul_of_nonneg_right ((flow_total (θ:=θ) (G:=fun k => G (i+k)) h.nn (l:=j)
                (fun k hk => (h.one _ (by omega)).le) hK hK' (dl_nonneg s) j le_rfl).trans_eq (by simp [dl])) hτ
          _ = τ := one_mul τ
      have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 h3)) hN.le
      rw [mul_sum, ← mul_assoc, mul_div_cancel₀ _ hN.ne'] at h6
      refine le_trans (sum_le_sum fun e _ => ?_) h6
      simp only [A, pw, Φ, show p ≤ j+1+n-j-1 by omega, true_and]
      split <;> split <;> simp
    · exact le_trans (le_of_eq (sum_eq_zero fun e _ => if_neg fun h4 => hp (by have := h4.1; simp only at this; omega))) (by positivity)
  have hB (j : Fin l) : ∑ e, B j e ≤ 3 * τ := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
    by_cases hp : p ≤ j
    · have hK2 : ∀ k x c, K (j+1+k) x c ≤ if c ∈ G (i+(j+1)+k) then θ c else 0 := fun k x c => by rw [add_assoc i]; exact hK' _ x c
      have h4 := load_back (u:=u) (K:=K) (n:=n) (t:=t) (Φ:=fun x c => Φ (nxt x (u c)) c) hK (fun x c => hΦ _ _) s
        (fun x => h.spread hK hK' (by omega) hp s x)
      have h5 : ∑ y, (∑ c, if ok y (u c) then K j (nxt y (u c)) c * Φ (nxt (nxt y (u c)) (u c)) c else 0) *
          flow u (fun i => K (j+1+i)) (dl y) n t ≤ τ := by
        calc _ ≤ ∑ y, τ * flow u (fun i => K (j+1+i)) (dl y) n t := sum_le_sum fun y _ => by
                refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq (sum_congr rfl fun c _ => ?_))
                  (one y j (by omega) (fun c => K j (nxt y (u c)) c) (fun c => hK' j _ c))) (flow_nonneg (fun k => hK _) (dl_nonneg y) n t)
                by_cases h7 : ok y (u c)
                · rw [if_pos h7, if_pos h7, (nxt_nxt h7).2]
                · rw [if_neg h7, if_neg h7]
          _ ≤ τ * 1 := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (flow_from_all (θ:=θ) (G:=fun k => G (i+(j+1)+k)) h.nn (l:=n)
                (fun k hk => (h.one _ (by omega)).le) (fun k => hK _) hK2 n le_rfl t) hτ
          _ = τ := mul_one τ
      have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 h3)) hN.le
      rw [mul_sum, ← mul_assoc, mul_div_cancel₀ _ hN.ne'] at h6
      refine le_trans (sum_le_sum fun e _ => ?_) h6
      simp only [B, pw, Φ, hp, true_and, lab_next s hj e]
      split <;> split <;> simp
    · exact le_trans (le_of_eq (sum_eq_zero fun e _ => if_neg fun h4 => hp h4.1)) (by positivity)
  refine (sum_le_sum fun e _ => key e).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ (6*τ) fun j _ => ?_).trans (le_of_eq ?_)
  · rw [sum_add_distrib]; linarith [hA j, hB j]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

end LargeTrees.Rows
