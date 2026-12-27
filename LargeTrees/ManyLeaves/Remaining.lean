import LargeTrees.ManyLeaves.FailurePiles
import LargeTrees.ManyLeaves.OnePile

/-!
# Class 2: what is left

`class2_large_sites`: in a Class 2 sequence of failures, apart from one vertex `b j` every pile is `o(N)`, and for every
`κ > 0` the vertices other than `b j` with more than `N^(1-κ)` leaves hold a fixed share of all vertices.
-/

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace LargeTrees.ManyLeaves

theorem class2_large_sites {S : TreeSeq} (hF : Failures S) (h2 : Class2 S) :
    ∃ b : ∀ j, Fin (S.N j), ∃ c : ℝ, 0 < c ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ v, v ≠ b j → (pile (S.G j) v : ℝ) ≤ δ * S.N j) ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ᶠ j in atTop,
        c * S.N j ≤ ((∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (S.N j : ℝ) ^ (1 - κ) < pile (S.G j) v), pile (S.G j) v : ℕ) : ℝ) := by
  have hb (j) : ∃ b : Fin (S.N j), ∀ v, pile (S.G j) v ≤ pile (S.G j) b := by
    haveI := (hF.1 j).1.isConnected.nonempty
    exact Finite.exists_max _
  choose b hb using hb
  obtain ⟨η, η0, hη⟩ := h2
  obtain ⟨η', η'0, ho⟩ := failures_linear_outside hF (half_pos η0)
  have hs (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, ∀ v, v ≠ b j → (pile (S.G j) v : ℝ) ≤ δ * S.N j := by
    filter_upwards [failures_one_linear_pile hF (failures_few_parents hF) hδ] with j h v hv
    refine le_of_not_lt fun h1 => hv (h v (b j) h1.le (h1.le.trans (Nat.cast_le.2 (hb j v))))
  obtain ⟨c, c0, ca, cb⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ η'/2 ∧ c ≤ η/4 :=
    ⟨min (η'/2) (η/4), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨b, c, c0, hs, fun κ hκ hκ1 => ?_⟩
  filter_upwards [ho, failures_few_medium_but_one hF b hs hκ hκ1 c0] with j h1 h2
  have N0 : (0:ℝ) ≤ S.N j := Nat.cast_nonneg _
  have h3 : 2 * c * S.N j + pile (S.G j) (b j) ≤ leafCount (S.G j) := by
    by_cases h : η/2 * S.N j ≤ pile (S.G j) (b j)
    · have := h1 (b j) h
      have h4 := mul_le_mul_of_nonneg_right ca N0
      linarith only [this, h4]
    · have h4 := mul_le_mul_of_nonneg_right cb N0
      linarith only [not_le.1 h, hη j, h4]
  have h4 : leafCount (S.G j) = pile (S.G j) (b j) +
      (∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (pile (S.G j) v : ℝ) ≤ (S.N j : ℝ) ^ (1 - κ)), pile (S.G j) v +
        ∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (S.N j : ℝ) ^ (1 - κ) < pile (S.G j) v), pile (S.G j) v) := by
    rw [← sum_pile, ← add_sum_erase _ _ (mem_univ (b j)), ← sum_filter_add_sum_filter_not (univ.erase (b j)) (fun v => (pile (S.G j) v : ℝ) ≤ (S.N j : ℝ) ^ (1 - κ))]
    congr 2 <;> refine sum_congr ?_ fun _ _ => rfl <;> ext v <;> simp
  have h5 : (leafCount (S.G j) : ℝ) = pile (S.G j) (b j) +
      (((∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (pile (S.G j) v : ℝ) ≤ (S.N j : ℝ) ^ (1 - κ)), pile (S.G j) v : ℕ) : ℝ) +
        ((∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (S.N j : ℝ) ^ (1 - κ) < pile (S.G j) v), pile (S.G j) v : ℕ) : ℝ)) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← h4]
  linarith only [h2, h3, h5]

end LargeTrees.ManyLeaves
