import LargeTrees.Rows.Complete

/-!
# Almost perfect tiling with tests

As `almost`, and in addition the uncovered objects have small mass for every one of many prescribed test functions.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

/-- **Almost perfect tiling with tests.** -/
theorem almost_with {η K : ℝ} (hη : 0 < η) (hK : 0 < K) : ∃ q γ : ℝ, 0 < q ∧ 0 < γ ∧ ∀ (S J : Type) [Fintype S] [Fintype J]
    [DecidableEq S] (O : Obj S) (E : Finset S) (w : S × S × S → ℝ) (f : J → S → ℝ) (N B : ℝ), 0 < N → 0 < B → O.Frac E w q →
    (∀ j s, 0 ≤ f j s ∧ f j s ≤ B) → (∀ j, ∑ s ∈ E, f j s ≤ K * N) → B * (Real.log (2 * Fintype.card J + 1) + 1) ≤ γ * N →
    ∃ F ⊆ E, F.val ∈ O.T ∧ ∀ j, ∑ s ∈ E \ F, f j s ≤ η * N := by
  obtain ⟨q, γ, hq, hγ, main⟩ := LargeTrees.Round.round_many (k:=3) (K:=K) (ε:=η) (by norm_num) hK hη
  refine ⟨q, γ/3, hq, by positivity, fun S J _ _ _ O E w f N B hN hB hw hf hfK hlog => ?_⟩
  let good : S × S × S → Prop := fun e => O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E
  let c : J → S × S × S → ℝ := fun j e => if good e then ∑ s ∈ tri e, f j s else 0
  have hout (s : S) (hs : s ∉ E) : load tri w s = 0 := sum_eq_zero fun e _ => by
    by_cases he : w e = 0
    · simp [he]
    · have : s ∉ tri e := fun h => hs ((hw.row e he).2 h)
      simp [inc, this]
  have hwc (j : J) : ∑ e, w e * c j e = ∑ s ∈ E, f j s := by
    have h1 : ∑ s, load tri w s * f j s = ∑ s ∈ E, f j s := by
      rw [← sum_subset (subset_univ E) fun s _ hs => by rw [hout s hs, zero_mul]]
      exact sum_congr rfl fun s hs => by rw [hw.load s hs, one_mul]
    rw [← h1]
    unfold load
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : w e = 0
    · simp [he]
    · simp only [c, if_pos (show good e from hw.row e he)]
      rw [← sum_inc tri e (f j), mul_sum]
      exact sum_congr rfl fun s _ => by ring
  obtain ⟨M, hM, hMj⟩ := main S (S × S × S) J tri w c N (3*B) hN (by positivity)
    (fun e => ⟨e.1, by simp [tri]⟩) (fun e => by exact_mod_cast card_le_three) hw.nn
    (fun s => by
      by_cases hs : s ∈ E
      · exact (hw.load s hs).le
      · rw [hout s hs]; exact zero_le_one)
    hw.link (fun j e => by
      simp only [c]
      split
      · refine ⟨sum_nonneg fun s _ => (hf j s).1, (sum_le_card_nsmul _ _ B fun s _ => (hf j s).2).trans ?_⟩
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_three) hB.le
      · exact ⟨le_rfl, by positivity⟩)
    (fun j => by rw [hwc]; exact hfK j) (by linarith)
  let M' := M.filter good
  have hdis : (M' : Set (S × S × S)).PairwiseDisjoint tri := fun e he f hf hne =>
    hM e (mem_filter.1 he).1 f (mem_filter.1 hf).1 hne
  refine ⟨M'.biUnion tri, biUnion_subset.2 fun e he => (mem_filter.1 he).2.2, ?_, fun j => ?_⟩
  · rw [val_eq_sum, sum_biUnion hdis]
    refine O.T.sum_mem fun e he => ?_
    have h2 := (mem_filter.1 he).2.1
    rw [← val_eq_sum, h2.val.1]
    exact h2.mem
  · have h3 : M'.biUnion tri ⊆ E := biUnion_subset.2 fun e he => (mem_filter.1 he).2.2
    have h1 := hMj j
    have hsum : ∑ e ∈ M, c j e = ∑ s ∈ M'.biUnion tri, f j s := by
      rw [sum_biUnion hdis, sum_filter]
    rw [hwc, hsum] at h1
    have h4 := sum_sdiff (f:=f j) h3
    linarith [(abs_le.1 h1).1]

end LargeTrees.Rows
