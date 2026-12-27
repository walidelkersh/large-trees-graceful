import Mathlib
import LargeTrees.LongChains.Placement.SecondMoments

/-!
# Classes 3/4: placing nearly all rows

A row `ρ : R` has a law `ℓ ρ` on outcomes `ω : Ω` (all its labels) and requests `q : Req`; request `q` asks for the slot `sl ρ q ω` (or nothing). If single slots have
probability `O(1/b)`, two requests of one row take two given slots with probability `O(1/b²)` and no slot is overloaded, then with high probability
all but `ε b` rows of every class can be placed on available slots without conflict. No assignment stage is needed.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Probability of an event. -/
noncomputable def pr {Ω : Type} [Fintype Ω] (p : Law Ω) (Q : Ω → Prop) : ℝ := mean p fun ω => ch (Q ω)

section
variable {Ω : Type} [Fintype Ω] {p : Law Ω}

theorem pr_nn (Q : Ω → Prop) : 0 ≤ pr p Q := by
  have := mono p (f := fun _ => 0) (g := fun ω => ch (Q ω)) fun _ => ch_nn _
  rwa [constant] at this
theorem pr_mono {Q Q' : Ω → Prop} (h : ∀ ω, Q ω → Q' ω) : pr p Q ≤ pr p Q' := mono _ fun ω => by
  by_cases h1 : Q ω
  · rw [ch_of h1, ch_of (h ω h1)]
  · rw [ch_not h1]; exact ch_nn _
theorem pr_ex {ι : Type} (S : Finset ι) (Q : ι → Ω → Prop) : pr p (fun ω => ∃ i ∈ S, Q i ω) ≤ ∑ i ∈ S, pr p (Q i) := by
  unfold pr
  rw [← mean_sum]
  refine mono _ fun ω => ?_
  by_cases h : ∃ i ∈ S, Q i ω
  · obtain ⟨i, hi, h1⟩ := h
    rw [ch_of ⟨i, hi, h1⟩]
    exact (ch_of h1).symm.le.trans (single_le_sum (f := fun i => ch (Q i ω)) (fun i _ => ch_nn _) hi)
  · rw [ch_not h]; exact sum_nonneg fun i _ => ch_nn _
theorem pr_not (Q : Ω → Prop) : pr p (fun ω => ¬ Q ω) = 1 - pr p Q := by
  unfold pr
  rw [eq_sub_iff_add_eq, ← add, ← constant p 1]
  refine congrArg _ (funext fun ω => ?_)
  by_cases h : Q ω
  · rw [ch_not (not_not.2 h), ch_of h, zero_add]
  · rw [ch_of h, ch_not h, add_zero]
end
variable {Ω R Req X T α : Type} [Fintype Ω] [Fintype R] [Fintype Req] [Fintype X] [Fintype T] [DecidableEq T] [Fintype α]

/-- The outcome is not bad and all requests of the row ask for different slots. -/
def Valid (sl : R → Req → Ω → Option X) (bd : R → Ω → Prop) (ρ : R) (ω : Ω) : Prop := ¬ bd ρ ω ∧ ∀ q q' x, sl ρ q ω = some x → sl ρ q' ω = some x → q = q'

end LargeTrees.LongChains
