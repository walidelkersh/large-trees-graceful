import Mathlib.Algebra.BigOperators.Field
import LargeTrees.Completion.Bounds

/-!
# Classes 3/4: total sizes of the pools

The pools of D.3 take on average `2 q n` ends, `6 q n` inner labels and at most `7 q n` lengths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

variable {n : ℕ}

theorem marg_sum (f : Inside n → Fin n) : ∑ j, marginal f j ≤ 1 := by
  unfold marginal
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun x _ => mem_univ (f x)]
  exact div_self_le_one _

theorem endMarg_sum (i : Fin 6) : ∑ j : Fin n, endMarginal i j ≤ 1 := by
  unfold endMarginal
  rw [← sum_div, sum_comm]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_card_nsmul _ _ 1 fun a _ => marg_sum _).trans_eq ?_
  rw [nsmul_eq_mul, mul_one]

theorem uProb_sum {q : ℝ} (hq : 0 ≤ q) : ∑ x : Fin n, uProb q x ≤ 2*(q*n) := by
  unfold uProb
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have h : 0 ≤ 2*(q*n) := by positivity
  by_cases hc : ((centralSet n).card : ℝ) = 0
  · rw [hc, zero_mul]; exact h
  · rw [mul_div_cancel₀ _ hc]

theorem pProb_sum {q : ℝ} (hq : 0 ≤ q) : ∑ x : Fin n, pProb q x ≤ 6*(q*n) := by
  unfold pProb
  rw [← mul_sum, sum_comm]
  have h : ∑ i : Fin 6, ∑ x : Fin n, marginal (fun w => w i) x ≤ 6 := (sum_le_card_nsmul _ _ 1 fun i _ => marg_sum _).trans_eq (by simp)
  have h2 : 0 ≤ q*n := by positivity
  linarith [mul_le_mul_of_nonneg_left h h2]

theorem dProb_sum {q : ℝ} (hq : 0 ≤ q) : ∑ x : Fin n, dProb q x ≤ 7*(q*n) := by
  have h2 : 0 ≤ q*n := by positivity
  have h0 : ∀ j : Fin n, 0 ≤ endMarginal 0 j + endMarginal 5 j + ∑ i : Fin 5, marginal (fun w => gap (w i.castSucc) (w i.succ)) j :=
    fun j => add_nonneg (add_nonneg (endMarginal_nonneg _ _) (endMarginal_nonneg _ _)) (sum_nonneg fun i _ => marginal_nonneg _ _)
  refine (sum_le_sum fun j _ => (?_ : dProb q j ≤ (q*n) * (endMarginal 0 j + endMarginal 5 j + ∑ i : Fin 5, marginal (fun w => gap (w i.castSucc) (w i.succ)) j))).trans ?_
  · unfold dProb; split_ifs
    · exact le_rfl
    · exact mul_nonneg h2 (h0 j)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_comm]
  have h : ∑ i : Fin 5, ∑ x : Fin n, marginal (fun w => gap (w i.castSucc) (w i.succ)) x ≤ 5 := (sum_le_card_nsmul _ _ 1 fun i _ => marg_sum _).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (endMarg_sum (n := n) 0) (endMarg_sum (n := n) 5)) h) h2]
end LargeTrees.LongChains
