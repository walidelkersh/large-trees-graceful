import Mathlib

/-!
# Class 2, large sites: walks of leaves and general position

**`walk_bal`**: a site with label `σ` below a vertex with label `π 0`. A walk `π 0, …, π K = 0` with steps `e i * β i`,
`e i = ±1`, `β i` a site label, puts the leaf `-e i * (π i - σ)` at the site `β i`; labels and lengths then agree.
**`child_bal`**: the leaf for a child of a site.
**`general_position`**: values `r i + M k`, `k ≤ card T`, avoiding the zeros of all affine forms in `T`.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem walk_bal (K : ℕ) (π β e : ℕ → ℤ) (σ : ℤ) (he : ∀ i < K, e i = 1 ∨ e i = -1)
    (hπ : ∀ i < K, π (i + 1) = π i + e i * β i) (h0 : π K = 0) :
    |σ| ::ₘ (Multiset.range K).map (fun i => |-e i * (π i - σ)|) =
      |π 0 - σ| ::ₘ (Multiset.range K).map fun i => |-e i * (π i - σ) - β i| := by
  have h1 : (Multiset.range K).map (fun i => |-e i * (π i - σ)|) = (Multiset.range K).map fun i => |π i - σ| :=
    Multiset.map_congr rfl fun i hi => by
      rcases he i (Multiset.mem_range.1 hi) with h | h <;> rw [h]
      · rw [neg_one_mul, abs_neg]
      · rw [neg_neg, one_mul]
  have h2 : (Multiset.range K).map (fun i => |-e i * (π i - σ) - β i|) =
      (Multiset.range K).map fun i => |π (i + 1) - σ| :=
    Multiset.map_congr rfl fun i hi => by
      rw [hπ i (Multiset.mem_range.1 hi)]
      rcases he i (Multiset.mem_range.1 hi) with h | h <;> rw [h]
      · rw [← abs_neg]; congr 1; ring
      · congr 1; ring
  have h3 : ∀ K : ℕ, |π K - σ| ::ₘ (Multiset.range K).map (fun i => |π i - σ|) =
      |π 0 - σ| ::ₘ (Multiset.range K).map fun i => |π (i + 1) - σ| := fun K => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, ih, Multiset.cons_swap (|π 0 - σ|)]
  rw [h1, h2, ← h3 K, h0, zero_sub, abs_neg]

/-- A child with label `f` below the site `σ`: the leaf `σ - f` at the site. -/
theorem child_bal (f σ : ℤ) : ({|f|, |σ - f|} : Multiset ℤ) = {|σ - f - σ|, |f - σ|} := by
  rw [show σ - f - σ = -f by ring, abs_neg, abs_sub_comm f σ]

theorem general_position {ι J : Type*} [DecidableEq ι] (S : Finset ι) (a : J → ι → ℤ) (b : J → ℤ) (r : ι → ℤ)
    {M : ℤ} (hM : 0 < M) (T : Finset J) (h : ∀ j ∈ T, ∃ i ∈ S, a j i ≠ 0) :
    ∃ x : ι → ℤ, (∀ i ∈ S, ∃ k : ℕ, k ≤ T.card ∧ x i = r i + M * k) ∧
      ∀ j ∈ T, ∑ i ∈ S, a j i * x i + b j ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty => exact ⟨r, by simp, fun j hj => by simpa using h j hj⟩
  | insert i S hi ih =>
    obtain ⟨x, x1, x2⟩ := ih (T.filter fun j => a j i = 0) fun j hj => by
      obtain ⟨hj, h0⟩ := mem_filter.1 hj
      obtain ⟨i', hi', h1⟩ := h j hj
      rcases mem_insert.1 hi' with rfl | hi'
      · exact absurd h0 h1
      · exact ⟨i', hi', h1⟩
    obtain ⟨c, hc⟩ : ∃ c : J → ℤ, ∀ j, c j = ∑ i ∈ S, a j i * x i + b j := ⟨_, fun _ => rfl⟩
    obtain ⟨k, hk, hk'⟩ := exists_mem_not_mem_of_card_lt_card
      (s := T.image fun j => ((-c j / a j i - r i) / M).toNat) (t := range (T.card + 1))
      (by rw [card_range]; exact Nat.lt_succ_of_le card_image_le)
    have hS : ∀ j, ∑ i' ∈ S, a j i' * Function.update x i (r i + M * k) i' = ∑ i' ∈ S, a j i' * x i' := fun j =>
      sum_congr rfl fun i' hi' => by
        have hne : i' ≠ i := fun e => hi (e ▸ hi')
        rw [Function.update_of_ne hne]
    refine ⟨Function.update x i (r i + M * k), fun i' hi' => ?_, fun j hj => ?_⟩
    · by_cases e : i' = i
      · subst e
        exact ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), Function.update_self _ _ _⟩
      · obtain ⟨k', h1, h2⟩ := x1 i' (mem_of_mem_insert_of_ne hi' e)
        exact ⟨k', h1.trans (card_filter_le _ _), by rw [Function.update_of_ne e, h2]⟩
    · rw [sum_insert hi, Function.update_self, hS, add_assoc, ← hc]
      by_cases h0 : a j i = 0
      · rw [h0, zero_mul, zero_add, hc]
        exact x2 j (mem_filter.2 ⟨hj, h0⟩)
      · intro h1
        refine hk' (mem_image.2 ⟨j, hj, ?_⟩)
        have h2 : -c j = a j i * (r i + M * k) := by linarith
        rw [h2, Int.mul_ediv_cancel_left _ h0, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hM.ne', Int.toNat_natCast]

end LargeTrees.ManyLeaves
