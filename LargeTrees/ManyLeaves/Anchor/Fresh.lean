import LargeTrees.ManyLeaves.Signed

/-!
# Anchor, module 1: fresh parameters

* `RF h a b`: neither of `a, b` is `2^i` times the other for `i ≤ h` (so `a ≠ b`). Seeds of the
  anchor labelling are pairwise `RF h`; every label is a seed divided by `2^k`, `k ≤ h`.
* `fresh`: a free parameter `y` from a candidate set can make finitely many affine forms
  `α k * y + β k` pairwise `RF h` and `RF h` to every old seed, once the candidate set is larger
  than the number of constraints, provided no two forms are identically in ratio `2^i`.
* `gridIn lo hi g r`: the members of `(lo, hi)` congruent to `r` mod `g`, as a counted Finset.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

/-- Ratio-free up to `2^h`. -/
def RF (h : ℕ) (a b : ℤ) : Prop := ∀ i ≤ h, a ≠ 2 ^ i * b ∧ b ≠ 2 ^ i * a

theorem RF.symm {h : ℕ} {a b : ℤ} (hab : RF h a b) : RF h b a := fun i hi =>
  ⟨(hab i hi).2, (hab i hi).1⟩

/-- **Fresh parameter.** -/
theorem fresh (h : ℕ) (X : Finset ℤ) (K : Finset ℕ) (α β : ℕ → ℤ) (hα : ∀ k ∈ K, α k ≠ 0)
    (hid : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ∀ i ≤ h, α k ≠ 2 ^ i * α k' ∨ β k ≠ 2 ^ i * β k')
    (C : Finset ℤ) (hC : 2 * (h + 1) * K.card * X.card + (h + 1) * K.card * K.card < C.card) :
    ∃ y ∈ C, (∀ k ∈ K, ∀ x ∈ X, RF h (α k * y + β k) x) ∧
      (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → RF h (α k * y + β k) (α k' * y + β k')) := by
  classical
  let I1 : Finset (ℕ × ℤ × ℕ × Bool) := K ×ˢ X ×ˢ range (h + 1) ×ˢ (univ : Finset Bool)
  let I2 : Finset (ℕ × ℕ × ℕ) := K ×ˢ K ×ˢ range (h + 1)
  let I := I1.disjSum (I2.filter fun x => x.1 ≠ x.2.1)
  let a : (ℕ × ℤ × ℕ × Bool) ⊕ (ℕ × ℕ × ℕ) → ℤ := Sum.elim
    (fun x => if x.2.2.2 then α x.1 else -(2 ^ x.2.2.1 * α x.1))
    (fun x => α x.1 - 2 ^ x.2.2 * α x.2.1)
  let b : (ℕ × ℤ × ℕ × Bool) ⊕ (ℕ × ℕ × ℕ) → ℤ := Sum.elim
    (fun x => if x.2.2.2 then β x.1 - 2 ^ x.2.2.1 * x.2.1 else x.2.1 - 2 ^ x.2.2.1 * β x.1)
    (fun x => β x.1 - 2 ^ x.2.2 * β x.2.1)
  have hcard : I.card < C.card := by
    have h1 : I1.card = K.card * (X.card * ((h + 1) * 2)) := by
      simp [I1, card_product]
    have h2 : (I2.filter fun x => x.1 ≠ x.2.1).card ≤ K.card * (K.card * (h + 1)) :=
      (card_filter_le _ _).trans (by simp [I2, card_product])
    have : I.card ≤ K.card * (X.card * ((h + 1) * 2)) + K.card * (K.card * (h + 1)) := by
      rw [card_disjSum, h1]; omega
    refine lt_of_le_of_lt this ?_
    nlinarith [hC]
  have hne : ∀ i ∈ I, a i ≠ 0 ∨ b i ≠ 0 := by
    intro i hi
    rcases i with ⟨k, x, j, c⟩ | ⟨k, k', j⟩
    · have hk : k ∈ K := (mem_product.1 (Finset.inl_mem_disjSum.1 hi)).1
      left
      cases c <;> simp [a, hα k hk]
    · obtain ⟨hm, hkk⟩ := mem_filter.1 (Finset.inr_mem_disjSum.1 hi)
      obtain ⟨hk, hm'⟩ := mem_product.1 hm
      obtain ⟨hk', hj⟩ := mem_product.1 hm'
      have hj' : j < h + 1 := by simpa using hj
      rcases hid k hk k' hk' hkk j (by omega) with h' | h'
      · left; simp only [a, Sum.elim_inr]; intro h0; exact h' (by linarith)
      · right; simp only [b, Sum.elim_inr]; intro h0; exact h' (by linarith)
  have m1 : ∀ k ∈ K, ∀ x ∈ X, ∀ i ≤ h, ∀ c, (Sum.inl (k, x, i, c) : _ ⊕ (ℕ × ℕ × ℕ)) ∈ I :=
    fun k hk x hx i hi c => Finset.inl_mem_disjSum.2 (mem_product.2 ⟨hk, mem_product.2
      ⟨hx, mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hi), mem_univ _⟩⟩⟩)
  have m2 : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ∀ i ≤ h,
      (Sum.inr (k, k', i) : (ℕ × ℤ × ℕ × Bool) ⊕ _) ∈ I :=
    fun k hk k' hk' hkk i hi => Finset.inr_mem_disjSum.2 (mem_filter.2
      ⟨mem_product.2 ⟨hk, mem_product.2 ⟨hk', mem_range.2 (Nat.lt_succ_of_le hi)⟩⟩, hkk⟩)
  obtain ⟨y, hyC, hy⟩ := exists_avoid C I a b hne hcard
  refine ⟨y, hyC, fun k hk x hx i hi => ⟨?_, ?_⟩, fun k hk k' hk' hkk i hi => ⟨?_, ?_⟩⟩
  · intro he
    have := hy _ (m1 k hk x hx i hi true)
    simp [a, b] at this
    exact this (by linear_combination he)
  · intro he
    have := hy _ (m1 k hk x hx i hi false)
    simp [a, b] at this
    exact this (by linear_combination he)
  · intro he
    have := hy _ (m2 k hk k' hk' hkk i hi)
    simp only [a, b, Sum.elim_inr] at this
    exact this (by linear_combination he)
  · intro he
    have := hy _ (m2 k' hk' k hk (Ne.symm hkk) i hi)
    simp only [a, b, Sum.elim_inr] at this
    exact this (by linear_combination he)

/-- The members of `(lo, hi)` congruent to `r` modulo `g`. -/
def gridIn (lo hi g r : ℤ) : Finset ℤ :=
  (range ((hi - lo - 1) / g).toNat).image fun k : ℕ => lo + 1 + (r - lo - 1) % g + g * k

theorem card_gridIn {lo hi g r : ℤ} (hg : 0 < g) :
    (gridIn lo hi g r).card = ((hi - lo - 1) / g).toNat := by
  unfold gridIn
  rw [card_image_of_injective _ fun k k' h => by
    have : g * (k : ℤ) = g * k' := by linarith
    exact_mod_cast mul_left_cancel₀ hg.ne' this, card_range]

theorem mem_gridIn {lo hi g r y : ℤ} (hg : 0 < g) (hy : y ∈ gridIn lo hi g r) :
    lo < y ∧ y < hi ∧ g ∣ y - r := by
  unfold gridIn at hy
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
  rw [mem_range] at hk
  have h0 := Int.emod_nonneg (r - lo - 1) hg.ne'
  have h1 := Int.emod_lt_of_pos (r - lo - 1) hg
  have hk' : (k : ℤ) < (hi - lo - 1) / g := by
    have := Int.lt_toNat.1 hk
    exact this
  have hk'' : (k : ℤ) + 1 ≤ (hi - lo - 1) / g := by omega
  have hdiv := Int.ediv_mul_le (hi - lo - 1) hg.ne'
  refine ⟨by nlinarith, ?_, ?_⟩
  · nlinarith
  · refine ⟨k + (r - lo - 1) / g * (-1) + 0, ?_⟩
    have := Int.emod_add_ediv (r - lo - 1) g
    linarith

/-- A grid in `(lo, hi)` has at least `(hi - lo) / g - 1` members. -/
theorem card_gridIn_ge {lo hi g r : ℤ} (hg : 0 < g) (n : ℕ) (hn : g * (n + 1) < hi - lo) :
    n ≤ (gridIn lo hi g r).card := by
  rw [card_gridIn hg]
  have : (n : ℤ) ≤ (hi - lo - 1) / g := by
    rw [Int.le_ediv_iff_mul_le hg]
    nlinarith
  omega

end LargeTrees.ManyLeaves.Anchor
