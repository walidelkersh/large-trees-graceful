import LargeTrees.Rows.Medium.CompletionCharges

/-!
# Charges of the lists of long lengths

A long length `d` uses copies at depth comparable to `m - d`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)}

/-- A copy at position `a` may complete the long length `d`. -/
def Dp (a d : Fin (m+1)) : Prop := m - d.val ≤ 3 * a.val ∧ 3 * a.val ≤ 2 * (m - d.val)

/-- Rows through `t` in the list of the long length `d`. -/
def Nl (u : C → Fin (m+1)) (d : Fin (m+1)) (t : Md C m) : ℝ :=
  ∑ c : C, ∑ x, if dst x (u c) = d ∧ t ∈ tri (rw' u x c) ∧ Dp (u c) d then (1:ℝ) else 0

theorem card_Dp {a : ℕ} (D : Finset (Fin (m+1))) (h : ∀ d ∈ D, m - d.val ≤ 3 * a ∧ 3 * a ≤ 2 * (m - d.val)) (h1 : ∀ d ∈ D, d.val ≤ m) :
    2 * D.card ≤ 3 * a + 2 := by
  have h2 : D.card ≤ (Icc ((3*a+1)/2) (3*a)).card := card_le_card_of_injOn (fun d => m - d.val)
    (fun d hd => mem_coe.2 (mem_Icc.2 (by have := h d (mem_coe.1 hd); dsimp only; omega)))
    (fun d hd d' hd' h3 => Fin.ext (by have := h1 d (mem_coe.1 hd); have := h1 d' (mem_coe.1 hd'); dsimp only at h3; omega))
  rw [Nat.card_Icc] at h2
  omega

theorem spill_long {γ B₁ : ℝ} (hγ : 0 < γ) (hB₁ : 0 ≤ B₁) (hJ : 1 ≤ J) {Dl : Finset (Fin (m+1))} (hDl : ∀ d ∈ Dl, d.val + J ≤ m ∧ 9 * m < 10 * d.val)
    {q : Fin (m+1) → ℝ} (hq : ∀ d ∈ Dl, γ * ((m - d.val : ℕ) : ℝ) ≤ q d)
    (mass : ∀ k : ℕ, J ≤ 3 * k → ((univ.filter fun c : C => (u c).val ≤ 2 * k).card : ℝ) ≤ B₁ * k)
    (t : Md C m) (ht : ∀ d ∈ Dl, t ≠ ln d) : ∑ d ∈ Dl, Nl u d t / q d ≤ (4 + B₁) / γ := by
  have hq0 (d) (hd : d ∈ Dl) : 0 < q d := by
    have h1 := hDl d hd
    have h2 : (0:ℝ) < ((m - d.val : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    exact (mul_pos hγ h2).trans_le (hq d hd)
  rcases t with c₀ | y₀ | d₀
  · let a := (u c₀).val
    have h1 (d) (hd : d ∈ Dl) : Nl u d (pc c₀) / q d ≤ if Dp (u c₀) d then 4 / (3 * a * γ) else 0 := by
      have h2 : Nl u d (pc c₀) ≤ if Dp (u c₀) d then 2 else 0 := by
        unfold Nl
        rw [sum_eq_single c₀ (fun c _ hc => sum_eq_zero fun x _ => if_neg fun h => hc (mem_rw_pc.1 h.2.1)) (fun h => absurd (mem_univ _) h)]
        by_cases h3 : Dp (u c₀) d
        · rw [if_pos h3]
          refine (sum_le_sum fun x _ => ?_).trans (two_lab (u c₀) d)
          by_cases h4 : dst x (u c₀) = d
          · rw [if_pos h4]; split <;> norm_num
          · rw [if_neg h4, if_neg fun h => h4 h.1]
        · rw [if_neg h3]; exact (sum_eq_zero fun x _ => if_neg fun h => h3 h.2.2).le
      by_cases h3 : Dp (u c₀) d
      · rw [if_pos h3] at h2 ⊢
        have h4 := hDl d hd
        have h5 : 0 < a := by unfold Dp at h3; dsimp only [a]; omega
        have h6 : (3 * a : ℝ) ≤ 2 * ((m - d.val : ℕ) : ℝ) := by exact_mod_cast h3.2
        have h7 : (0:ℝ) < a := Nat.cast_pos.2 h5
        rw [div_le_div_iff₀ (hq0 d hd) (by positivity)]
        have h8 := mul_le_mul_of_nonneg_right h6 hγ.le
        calc _ ≤ 2 * (3 * a * γ) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ 4 * (γ * ((m - d.val : ℕ) : ℝ)) := by linarith only [h8]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hq d hd) (by norm_num)
      · rw [if_neg h3] at h2 ⊢
        exact div_nonpos_of_nonpos_of_nonneg h2 (hq0 d hd).le
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 := card_Dp (a:=a) (Dl.filter (Dp (u c₀))) (fun d hd => (mem_filter.1 hd).2) fun d hd => by have := d.2; omega
    rcases Nat.eq_zero_or_pos a with h3 | h3
    · rw [h3]; simp only [CharP.cast_eq_zero, mul_zero, zero_mul, div_zero]; positivity
    · have h4 : (1:ℝ) ≤ a := by exact_mod_cast h3
      have h5 : 2 * ((Dl.filter (Dp (u c₀))).card : ℝ) ≤ 3 * a + 2 := by exact_mod_cast h2
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hγ]
      have h6 : 4 * ((Dl.filter (Dp (u c₀))).card : ℝ) ≤ (4 + B₁) * (3 * a) := by
        have := mul_nonneg hB₁ (show (0:ℝ) ≤ 3 * a by positivity)
        linarith only [h5, h4, this]
      calc _ = 4 * ((Dl.filter (Dp (u c₀))).card : ℝ) * γ := by ring
        _ ≤ (4 + B₁) * (3 * a) * γ := mul_le_mul_of_nonneg_right h6 hγ.le
        _ = _ := by ring
  · let k := m - y₀.val
    have hy := y₀.2
    have geo (d) (hd : d ∈ Dl) (c : C) (h1 : dst y₀ (u c) = d) (h2 : Dp (u c) d) : J ≤ 3 * k ∧ (u c).val ≤ 2 * k ∧ 3 * k ≤ 2 * (m - d.val) := by
      have h3 := hDl d hd
      have h4 := congrArg Fin.val h1
      have h5 := (u c).2
      simp only [dst] at h4
      unfold Dp at h2
      dsimp only [k]
      omega
    have h1 (d) (hd : d ∈ Dl) : Nl u d (lb y₀) / q d ≤ ∑ c : C, if dst y₀ (u c) = d ∧ J ≤ 3 * k ∧ (u c).val ≤ 2 * k then 2 / (3 * k * γ) else 0 := by
      have h2 : Nl u d (lb y₀) = ∑ c : C, if dst y₀ (u c) = d ∧ Dp (u c) d then (1:ℝ) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_eq_single y₀ (fun x _ hx => if_neg fun h => hx (mem_rw_lb.1 h.2.1)) (fun h => absurd (mem_univ _) h)]
        by_cases h3 : dst y₀ (u c) = d ∧ Dp (u c) d
        · rw [if_pos h3, if_pos ⟨h3.1, mem_rw_lb.2 rfl, h3.2⟩]
        · rw [if_neg h3, if_neg fun h => h3 ⟨h.1, h.2.2⟩]
      rw [h2, sum_div]
      refine sum_le_sum fun c _ => ?_
      by_cases h3 : dst y₀ (u c) = d ∧ Dp (u c) d
      · obtain ⟨g1, g2, g3⟩ := geo d hd c h3.1 h3.2
        rw [if_pos h3, if_pos ⟨h3.1, g1, g2⟩]
        have h5 : (0:ℝ) < k := Nat.cast_pos.2 (by omega)
        have h6 : (3 * k : ℝ) ≤ 2 * ((m - d.val : ℕ) : ℝ) := by exact_mod_cast g3
        rw [div_le_div_iff₀ (hq0 d hd) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h6 hγ.le, hq d hd]
      · rw [if_neg h3, zero_div]; split <;> positivity
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    have h2 (c : C) : ∑ d ∈ Dl, (if dst y₀ (u c) = d ∧ J ≤ 3 * k ∧ (u c).val ≤ 2 * k then 2 / (3 * k * γ) else 0) ≤
        if J ≤ 3 * k ∧ (u c).val ≤ 2 * k then 2 / (3 * k * γ) else 0 := by
      have h0 : (0:ℝ) ≤ 2 / (3 * k * γ) := by positivity
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ Dl) fun d _ _ => by split; exact h0; exact le_rfl).trans (le_of_eq ?_)
      rw [sum_eq_single (dst y₀ (u c)) (fun d _ hd => if_neg fun h => hd h.1.symm) (fun h => absurd (mem_univ _) h)]
      simp only [true_and]
    refine (sum_le_sum fun c _ => h2 c).trans ?_
    by_cases h3 : J ≤ 3 * k
    · simp only [h3, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h5 : (0:ℝ) < k := Nat.cast_pos.2 (by omega)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hγ]
      have h6 := mass k h3
      have h7 : ((univ.filter fun c : C => (u c).val ≤ 2 * k).card : ℝ) * 2 ≤ (4 + B₁) * (3 * k) := by
        have := mul_nonneg hB₁ h5.le
        linarith only [h6, this, h5]
      calc _ ≤ (4 + B₁) * (3 * k) * γ := mul_le_mul_of_nonneg_right h7 hγ.le
        _ = _ := by ring
    · simp only [h3, false_and, if_false, sum_const_zero]; positivity
  · refine (le_of_eq (sum_eq_zero fun d hd => ?_)).trans (by positivity)
    have h1 : Nl u d (ln d₀) = 0 := sum_eq_zero fun c _ => sum_eq_zero fun x _ => if_neg fun h =>
      ht d hd (congrArg ln ((mem_rw_ln.1 h.2.1).symm.trans h.1))
    exact (congrArg (· / q d) h1).trans (zero_div _)

end LargeTrees.Rows
