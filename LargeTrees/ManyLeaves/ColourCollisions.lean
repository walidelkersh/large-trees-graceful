import LargeTrees.ManyLeaves.GeneralPosition

/-!
# Class 2, large sites: colours and collisions

**`exists_colour`**: if every vertex points to at most one other, three colours suffice.
**`general_labels`**: affine labels; small values of the variables for which two labels do not agree, unless their difference
is constant, and are not opposite, unless their sum is.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem exists_colour {V : Type*} [DecidableEq V] (n : V → V) (S : Finset V) :
    ∃ c : V → Fin 3, ∀ m ∈ S, n m ∈ S → n m ≠ m → c m ≠ c (n m) := by
  induction' hk : S.card with k ih generalizing S
  · rw [card_eq_zero] at hk; subst hk; exact ⟨fun _ => 0, by simp⟩
  obtain ⟨m₀, h0, h1⟩ := exists_card_fiber_le_of_card_le_mul (s := S) (t := S) (f := n) (n := 1)
    (card_pos.1 (by omega)) (by rw [mul_one])
  obtain ⟨c, hc⟩ := ih (S.erase m₀) (by rw [card_erase_of_mem h0, hk, Nat.add_sub_cancel])
  obtain ⟨d, -, hd⟩ := exists_mem_not_mem_of_card_lt_card (s := insert (c (n m₀)) ((S.filter fun x => n x = m₀).image c))
    (t := (univ : Finset (Fin 3))) (by
      have := card_insert_le (c (n m₀)) ((S.filter fun x => n x = m₀).image c)
      have := (card_image_le (s := S.filter fun x => n x = m₀) (f := c)).trans h1
      rw [card_univ, Fintype.card_fin]; omega)
  rw [mem_insert, not_or] at hd
  refine ⟨Function.update c m₀ d, fun m hm hn hne => ?_⟩
  by_cases e : m = m₀
  · subst e
    rw [Function.update_self, Function.update_of_ne hne]; exact hd.1
  · rw [Function.update_of_ne e]
    by_cases e' : n m = m₀
    · rw [e', Function.update_self]
      exact fun h => hd.2 (mem_image.2 ⟨m, mem_filter.2 ⟨hm, e'⟩, h⟩)
    · rw [Function.update_of_ne e']
      exact hc m (mem_erase.2 ⟨e, hm⟩) (mem_erase.2 ⟨e', hn⟩) hne

theorem general_labels {ι J : Type*} [DecidableEq ι] [DecidableEq J] (S : Finset ι) (I : Finset J) (a : J → ι → ℤ) (b : J → ℤ)
    (r : ι → ℤ) {M : ℤ} (hM : 0 < M) :
    ∃ x : ι → ℤ, (∀ i ∈ S, ∃ k : ℕ, k ≤ 2 * I.card ^ 2 ∧ x i = r i + M * k) ∧
      ∀ j ∈ I, ∀ j' ∈ I,
        ((∃ i ∈ S, a j i ≠ a j' i) → ∑ i ∈ S, a j i * x i + b j ≠ ∑ i ∈ S, a j' i * x i + b j') ∧
        ((∃ i ∈ S, a j i ≠ -a j' i) → ∑ i ∈ S, a j i * x i + b j ≠ -(∑ i ∈ S, a j' i * x i + b j')) := by
  classical
  obtain ⟨x, x1, x2⟩ := general_position S (fun q : J × J × Bool => fun i => if q.2.2 then a q.1 i - a q.2.1 i else a q.1 i + a q.2.1 i)
    (fun q => if q.2.2 then b q.1 - b q.2.1 else b q.1 + b q.2.1) r hM
    ((I ×ˢ I ×ˢ univ).filter fun q => ∃ i ∈ S, (if q.2.2 then a q.1 i - a q.2.1 i else a q.1 i + a q.2.1 i) ≠ 0)
    fun q hq => (mem_filter.1 hq).2
  refine ⟨x, fun i hi => ?_, fun j hj j' hj' => ⟨fun ⟨i, hi, h1⟩ e => ?_, fun ⟨i, hi, h1⟩ e => ?_⟩⟩
  · obtain ⟨k, h1, h2⟩ := x1 i hi
    refine ⟨k, h1.trans ((card_filter_le _ _).trans ?_), h2⟩
    rw [card_product, card_product, card_univ, Fintype.card_bool]; exact le_of_eq (by ring)
  · refine x2 (j, j', true) (mem_filter.2 ⟨by simp [hj, hj'], i, hi, by simpa using sub_ne_zero.2 h1⟩) ?_
    simp only [if_true, sub_mul, sum_sub_distrib]
    linear_combination e
  · refine x2 (j, j', false) (mem_filter.2 ⟨by simp [hj, hj'], i, hi, by
      simpa using fun h => h1 (eq_neg_of_add_eq_zero_left h)⟩) ?_
    simp only [Bool.false_eq_true, if_false, add_mul, sum_add_distrib]
    linear_combination e

end LargeTrees.ManyLeaves
