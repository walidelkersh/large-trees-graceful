import Mathlib

/-!
# Class 2: the six connecting edges (`chains.tex`)

Each lemma is one row of a table in the paper: the new ranks on the left, the absolute edge
differences on the right, as multisets over `ℤ`.

* `connect6`: the six-edge connection from `U` to `V` (`chains.tex`, "Six connecting edges").
-/

namespace LargeTrees.ManyLeaves

open Multiset

/-- Vertices `U → Y → U-Y → U-2Y → S-Y → V+S-Y → V` with `U = V + 2S`: the lengths are the new ranks. -/
theorem connect6 {U V S Y : ℤ} (hU : U = V + 2 * S) (hV : 0 < V) (h1 : S < 3 * Y)
    (h2 : 3 * Y < 2 * S) :
    ({|Y - U|, |U - Y - Y|, |U - 2 * Y - (U - Y)|, |S - Y - (U - 2 * Y)|, |V + S - Y - (S - Y)|,
      |V - (V + S - Y)|} : Multiset ℤ) = {Y, U - Y, U - 2 * Y, S - Y, V + S - Y, V} := by
  subst hU
  have e1 : |Y - (V + 2 * S)| = V + 2 * S - Y := by rw [abs_of_neg] <;> linarith
  have e2 : |V + 2 * S - Y - Y| = V + 2 * S - 2 * Y := by rw [abs_of_pos] <;> linarith
  have e3 : |V + 2 * S - 2 * Y - (V + 2 * S - Y)| = Y := by rw [abs_of_neg] <;> linarith
  have e4 : |S - Y - (V + 2 * S - 2 * Y)| = V + S - Y := by rw [abs_of_neg] <;> linarith
  have e5 : |V + S - Y - (S - Y)| = V := by rw [abs_of_pos] <;> linarith
  have e6 : |V - (V + S - Y)| = S - Y := by rw [abs_of_neg] <;> linarith
  rw [e1, e2, e3, e4, e5, e6]
  simp only [insert_eq_cons, ← singleton_add]
  abel

end LargeTrees.ManyLeaves
