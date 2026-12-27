import Mathlib
import LargeTrees.Completion.Pools

/-!
# Classes 3/4: edits of the pools, and from a full labelling to `Good`
-/

namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

private lemma editCost_le_three {n : ℕ} {S T : Finset (Fin n)} {e : ℝ}
    (h1 : ((S \ T).card : ℝ) ≤ e) (h2 : (T.card : ℝ) ≤ (S.card : ℝ) + e) :
    (editCost S T : ℝ) ≤ 3 * e := by
  have hST : (T \ S).card + S.card = (S \ T).card + T.card := by
    calc (T \ S).card + S.card
        = (T ∪ S).card := card_sdiff_add_card T S
      _ = (S ∪ T).card := by rw [union_comm]
      _ = (S \ T).card + T.card := (card_sdiff_add_card S T).symm
  have hST' : ((T \ S).card : ℝ) + (S.card : ℝ) = ((S \ T).card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast hST
  have hU : (editCost S T : ℝ) ≤ ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by
    unfold editCost
    exact_mod_cast card_union_le (S \ T) (T \ S)
  linarith

/-- **Few edits.** -/
theorem permitted_of {n : ℕ} {ω : Completion.Draw n → Hue} {ρ e : ℝ} {E P D : Finset (Fin n)} (hE : E ⊆ initE ω) (hE' : ((initE ω).card : ℝ) ≤ E.card + e)
    (hP : ((initP ω \ P).card : ℝ) ≤ e) (hP' : (P.card : ℝ) ≤ (initP ω).card + e) (hD : D ⊆ lengthSet n) (hD1 : ((initD ω \ D).card : ℝ) ≤ e) (hD' : (D.card : ℝ) ≤ (initD ω).card + e)
    (hd : Disjoint E P) (he : 3*e ≤ ρ*n) : Permitted ω ρ E P D := by
  have he0 : 0 ≤ e := (Nat.cast_nonneg (initP ω \ P).card : (0 : ℝ) ≤ _).trans hP
  have hEs : E \ initE ω = ∅ := sdiff_eq_empty_iff_subset.2 hE
  have hEc : ((initE ω \ E).card : ℝ) + (E.card : ℝ) = ((initE ω).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hE
  have hedE : (editCost (initE ω) E : ℝ) ≤ ρ * n := by
    have hed : editCost (initE ω) E = (initE ω \ E).card := by
      unfold editCost
      rw [hEs, union_empty]
    rw [hed]
    linarith
  refine ⟨hE.trans (by unfold initE; exact filter_subset _ _), hD, hd, hedE,
    (editCost_le_three hP hP').trans he, (editCost_le_three hD1 hD').trans he⟩

end LargeTrees.LongChains
