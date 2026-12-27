import Mathlib

/-!
# Classes 3/4: slopes for the forks of Class 3 (Younso, `fork.tex` §3)

A fork with two arms of 32 edges and a third edge, placed with slopes `slp 0 = 6` (centre), `slp i` (arms) and `14` (third neighbour), covers more
lengths than half its label load. One path that runs down and up the same slopes carries the flanks of eight forks and costs little.
-/

namespace LargeTrees.LongChains
open Finset

/-- Slopes along an arm, found by dynamic programming; only `fork_gain` matters. -/
def slopes : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 28, 31, 35, 40, 46, 53, 61, 72, 86, 104, 128, 162, 212, 289, 418, 659, 1200]
def slp (i : ℕ) : ℕ := slopes.getD i 1200

theorem slp_pos (i : ℕ) : 6 ≤ slp i ∧ slp i ≤ 1200 := by
  by_cases h : i < 33
  · interval_cases i <;> decide
  · unfold slp; rw [List.getD_eq_default _ _ (by simpa [slopes] using not_lt.1 h)]; decide

private theorem gain_q : (1/20 : ℚ) ≤ 8*(2*∑ i ∈ range 32, 1/((slp i : ℚ) + slp (i+1)) + 1/((slp 0 : ℚ) + 14) - 1/2*(2*∑ i ∈ range 33, 1/(slp i : ℚ) - 1/slp 0 + 1/14)) +
    (2*∑ i ∈ range 32, (1/((slp i : ℚ) + slp (i+1)) - (1/(slp i : ℚ) + 1/slp (i+1))/4) - 1/(2*slp 32)) := by decide +kernel

/-- **Gain of eight forks and their path.** First bracket: lengths minus half the labels of one fork; second bracket: the same for the path. -/
theorem fork_gain : (1/20 : ℝ) ≤ 8*(2*∑ i ∈ range 32, 1/((slp i : ℝ) + slp (i+1)) + 1/((slp 0 : ℝ) + 14) - 1/2*(2*∑ i ∈ range 33, 1/(slp i : ℝ) - 1/slp 0 + 1/14)) +
    (2*∑ i ∈ range 32, (1/((slp i : ℝ) + slp (i+1)) - (1/(slp i : ℝ) + 1/slp (i+1))/4) - 1/(2*slp 32)) := by
  have h := (Rat.cast_le (K := ℝ)).2 gain_q
  push_cast at h; exact h

end LargeTrees.LongChains
