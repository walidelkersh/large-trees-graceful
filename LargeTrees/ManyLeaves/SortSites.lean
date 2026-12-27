import Mathlib

/-!
# Class 2, large sites: sorting the sites into batches

**`exists_sorted`**: enumeration of a finite set by decreasing pile. **`batch_sum`**: consecutive batches of `d` sites; the sum of their
smallest piles is a constant share of all piles.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem exists_sorted {V : Type*} [DecidableEq V] [Inhabited V] (D : V → ℕ) (X : Finset V) :
    ∃ e : ℕ → V, (∀ i < X.card, e i ∈ X) ∧ (∀ i < X.card, ∀ j < X.card, e i = e j → i = j) ∧
      (∀ i j, i ≤ j → j < X.card → D (e j) ≤ D (e i)) ∧ ∀ x ∈ X, ∃ i < X.card, e i = x := by
  induction' hk : X.card with k ih generalizing X
  · exact ⟨fun _ => default, by simp, by simp, by simp, by rw [card_eq_zero.1 hk]; simp⟩
  obtain ⟨m, hm, hmax⟩ := X.exists_max_image D (card_pos.1 (by omega))
  obtain ⟨e, e1, e2, e3, e4⟩ := ih (X.erase m) (by rw [card_erase_of_mem hm, hk]; rfl)
  refine ⟨fun i => if i = 0 then m else e (i - 1), fun i hi => ?_, fun i hi j hj h => ?_, fun i j hij hj => ?_, fun x hx => ?_⟩
  · simp only; split_ifs with h
    · exact hm
    · exact mem_of_mem_erase (e1 _ (by omega))
  · simp only at h
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd h.symm (ne_of_mem_erase (e1 (j - 1) (by omega)))
    · exact absurd h (ne_of_mem_erase (e1 (i - 1) (by omega)))
    · have := e2 _ (by omega) _ (by omega) h; omega
  · simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact hmax _ (mem_of_mem_erase (e1 _ (by omega)))
    · exact e3 _ _ (by omega) (by omega)
  · by_cases h : x = m
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · obtain ⟨i, hi, h1⟩ := e4 x (mem_erase.2 ⟨h, hx⟩)
      exact ⟨i + 1, by omega, by simp [h1]⟩

/-- `f`: decreasing piles, `a` reserved places, batches of `d`. -/
theorem batch_sum {f : ℕ → ℕ} {c a d B : ℕ} (hd : 0 < d) (hf : ∀ i j, i ≤ j → j < c → f j ≤ f i) (hB : ∀ i < c, f i ≤ B) :
    ∑ i ∈ range c, f i ≤ (a + d) * B + d * ∑ k ∈ range ((c - a) / d), f (a + k * d + (d - 1)) := by
  classical
  have key : ∀ i ∈ range c, f i ≤ (if i < a + d then B else 0) +
      ∑ k ∈ range ((c - a) / d), if a + d + k * d ≤ i ∧ i < a + d + k * d + d then f (a + k * d + (d - 1)) else 0 := fun i hi => by
    have hi := mem_range.1 hi
    by_cases h : i < a + d
    · rw [if_pos h]; exact (hB i hi).trans (Nat.le_add_right _ _)
    · rw [if_neg h, zero_add]
      obtain ⟨k, hk⟩ : ∃ k, k = (i - a - d) / d := ⟨_, rfl⟩
      have h1 := Nat.div_add_mod (i - a - d) d
      have h2 := Nat.mod_lt (i - a - d) hd
      rw [← hk, mul_comm] at h1
      have h3 : k < (c - a) / d := (Nat.lt_iff_add_one_le).2 ((Nat.le_div_iff_mul_le hd).2 (by rw [add_mul, one_mul]; omega))
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 h3))
      rw [if_pos (by omega)]
      exact hf _ _ (by omega) hi
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_comm, mul_sum]
  refine Nat.add_le_add ?_ (sum_le_sum fun k _ => ?_)
  · rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_le_card fun i hi => ?_).trans (card_range (a + d)).le)
    exact mem_range.2 (mem_filter.1 hi).2
  · rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_le_card (t := Ico (a + d + k * d) (a + d + k * d + d)) fun i hi => ?_).trans (by rw [Nat.card_Ico]; omega))
    exact mem_Ico.2 (mem_filter.1 hi).2

end LargeTrees.ManyLeaves
