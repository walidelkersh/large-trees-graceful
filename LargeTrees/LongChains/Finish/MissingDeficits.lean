import LargeTrees.LongChains.Finish.MissingLengths

/-!
# Classes 3/4: number of missing deficits

**`miss_count`**: scales `2^j U` with used deficits `Us j`, main rows of size `B` with used deficits `Ub`. If the expected supply is almost full between `lo` and `hi`, then only few deficits `X` in between are used by nobody.
**`miss_small`**: the form needed by `repair_fin`.
-/

namespace LargeTrees.LongChains
open Finset

/-- **Few missing deficits.** -/
theorem miss_count {U m nb lo hi B sb : ℕ} {n : ℕ → ℕ} {ε : ℕ → ℝ} {δ η εb κ E₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : ∀ j < m, 0 ≤ ε j ∧ n j * ε j ≤ η*(2^j*U : ℕ)) (hεb : 0 ≤ εb ∧ nb * εb ≤ η*B) (hκ : 0 ≤ κ) (s : ℕ → ℕ) (hs : ∀ j, 0 < s j ∧ (s j : ℝ) ≤ δ*(2^j*U : ℕ)) (hsb : 0 < sb ∧ (sb : ℝ) ≤ δ*B) {ld : ℕ → ℕ → ℝ} {lb : ℕ → ℝ}
    (l0 : ∀ j k, 0 ≤ ld j k) (l1 : ∀ j k, ld j k ≤ 1) (sup : ∀ j k, ld j k ≠ 0 → k < n j*s j ∧ 2^j*U ≤ k) (b0 : ∀ k, 0 ≤ lb k) (b1 : ∀ k, lb k ≤ 1) (bup : ∀ k, lb k ≠ 0 → k < nb*sb ∧ B ≤ k) (Us : ℕ → Finset ℕ) (Ub X : Finset ℕ)
    (h : ∀ j < m, ∀ i < n j, ∑ k ∈ Ico (i*s j) ((i+1)*s j), ld j k - ε j ≤ ((Us j).filter fun k => i*s j ≤ k ∧ k < (i+1)*s j).card)
    (hb : ∀ i < nb, ∑ k ∈ Ico (i*sb) ((i+1)*sb), lb k - εb ≤ (Ub.filter fun k => i*sb ≤ k ∧ k < (i+1)*sb).card)
    (d1 : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (Us i) (Us j)) (d2 : ∀ j < m, Disjoint (Us j) Ub) (d3 : ∀ j < m, Disjoint X (Us j)) (d4 : Disjoint X Ub)
    (full : (Ioo lo hi).card - κ*hi - E₀ ≤ ∑ k ∈ Ioo lo hi, (∑ j ∈ range m, ld j k + lb k)) :
    ((X.filter fun k => lo < k ∧ k < hi).card : ℝ) ≤ κ*hi + E₀ + 3*(2*δ + η)*hi := by
  have c0 : (0:ℝ) ≤ 2*δ + η := by positivity
  have a1 := scales_use (lo := lo) (hi := hi) hδ hη hε s hs l0 l1 sup Us h
  have a2 : ∑ k ∈ Ioo lo hi, lb k - (2*δ + η)*hi ≤ ((Ub.filter fun k => lo < k ∧ k < hi).card : ℝ) := by
    by_cases hB : B ≤ hi
    · refine le_trans (sub_le_sub_left ?_ _) (cell_use hsb.1 b0 b1 (fun k hk => (bup k hk).1) Ub hεb.1 hb)
      have h1 : (B:ℝ) ≤ hi := by exact_mod_cast hB
      calc 2*(sb:ℝ) + nb*εb ≤ 2*(δ*B) + η*B := by linarith [hsb.2, hεb.2]
        _ = (2*δ + η)*B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 c0
    · rw [sum_eq_zero fun k hk => by_contra fun h1 => absurd (bup k h1).2 (by have := (mem_Ioo.1 hk).2; omega)]
      have : (0:ℝ) ≤ (2*δ + η)*hi := by positivity
      have h2 : (0:ℝ) ≤ ((Ub.filter fun k => lo < k ∧ k < hi).card : ℝ) := Nat.cast_nonneg _
      linarith
  have a3 : (X.filter fun k => lo < k ∧ k < hi).card + ((Ub.filter fun k => lo < k ∧ k < hi).card + ∑ j ∈ range m, ((Us j).filter fun k => lo < k ∧ k < hi).card) ≤ (Ioo lo hi).card := by
    rw [← card_biUnion fun i hi j hj hij => disjoint_filter_filter (d1 i (mem_range.1 hi) j (mem_range.1 hj) hij),
      ← card_union_of_disjoint ((disjoint_biUnion_right _ _ _).2 fun j hj => (disjoint_filter_filter (d2 j (mem_range.1 hj)).symm)),
      ← card_union_of_disjoint (disjoint_union_right.2 ⟨disjoint_filter_filter d4, (disjoint_biUnion_right _ _ _).2 fun j hj => disjoint_filter_filter (d3 j (mem_range.1 hj))⟩)]
    refine card_le_card fun k hk => mem_Ioo.2 ?_
    rcases mem_union.1 hk with hk | hk
    · exact (mem_filter.1 hk).2
    rcases mem_union.1 hk with hk | hk
    · exact (mem_filter.1 hk).2
    · obtain ⟨j, -, hk⟩ := mem_biUnion.1 hk; exact (mem_filter.1 hk).2
  have a4 := (Nat.cast_le (α := ℝ)).2 a3
  push_cast at a4
  have a5 : (((Ioo lo hi).card : ℕ):ℝ) ≤ hi := by rw [Nat.card_Ioo]; exact_mod_cast (by omega : hi - lo - 1 ≤ hi)
  rw [sum_add_distrib, sum_comm] at full
  have a6 := mul_le_mul_of_nonneg_left a5 hκ
  linarith

/-- A supply with a relative loss gives the form of `miss_count`. -/
theorem full_of {κ E : ℝ} (h : 0 ≤ κ) (lo hi : ℕ) : ((Ioo lo hi).card : ℝ) - κ*hi - E ≤ (1-κ)*(Ioo lo hi).card - E := by
  have h1 : (((Ioo lo hi).card : ℕ):ℝ) ≤ hi := by rw [Nat.card_Ioo]; exact_mod_cast (by omega : hi - lo - 1 ≤ hi)
  linarith [mul_le_mul_of_nonneg_left h1 h]

/-- **The condition of the repair step.** `c h` choices for the deficit `h`. -/
theorem miss_small {X : Finset ℕ} {h : ℕ} {ν c E₀ : ℝ} (cnt : ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ ν*h + E₀) (hc : 2*(ν*h + E₀) < c*h) {N : ℕ} (hN : c*h ≤ N) :
    2*(X.filter fun k => k < h ∧ 2*h ≤ 3*k).card < N := by
  have h1 : (X.filter fun k => k < h ∧ 2*h ≤ 3*k).card ≤ (X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card :=
    card_le_card fun k hk => by obtain ⟨a1, a2, a3⟩ := mem_filter.1 hk; exact mem_filter.2 ⟨a1, by omega, a2⟩
  have h2 := (Nat.cast_le (α := ℝ)).2 h1
  have h3 : ((2*(X.filter fun k => k < h ∧ 2*h ≤ 3*k).card : ℕ):ℝ) < N := by push_cast; linarith
  exact_mod_cast h3
end LargeTrees.LongChains
