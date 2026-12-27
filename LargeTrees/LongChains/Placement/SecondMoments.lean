import Graceful.Concentration

/-!
# Classes 3/4: indicators and means

`ch`: indicator of a proposition; `mean_sum`: means of sums; `Depends.mul'`: trials used by a product.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Indicator. -/
def ch (p : Prop) : ℝ := if p then 1 else 0

theorem ch_nn (p : Prop) : 0 ≤ ch p := by unfold ch; split <;> norm_num
theorem ch_le (p : Prop) : ch p ≤ 1 := by unfold ch; split <;> norm_num

theorem ch_of {p : Prop} (h : p) : ch p = 1 := if_pos h
theorem ch_not {p : Prop} (h : ¬ p) : ch p = 0 := if_neg h
theorem ch_and (p q : Prop) : ch p * ch q = ch (p ∧ q) := by
  by_cases h : p
  · by_cases h' : q
    · rw [ch_of h, ch_of h', ch_of ⟨h, h'⟩, mul_one]
    · rw [ch_not h', ch_not (not_and_of_not_right _ h'), mul_zero]
  · rw [ch_not h, ch_not (not_and_of_not_left _ h), zero_mul]

variable {T α U I Ψ A : Type} [Fintype T] [DecidableEq T] [Fintype α] [Fintype Ψ] {P : T → Law α} {E₀ C₀ δ : ℝ} {K : ℕ}

theorem mean_sum (p : Law α) {ι : Type} (S : Finset ι) (f : ι → α → ℝ) : mean p (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, mean p (f i) := by
  unfold mean; simp only [mul_sum]; exact sum_comm

omit [Fintype T] [Fintype α] in
theorem Depends.mul' {s t : Finset T} {F G : (T → α) → ℝ} (h : Depends s F) (h' : Depends t G) : Depends (s ∪ t) (fun x => F x * G x) :=
  fun x y hxy => by
    dsimp only
    rw [h x y fun i hi => hxy i (mem_union_left _ hi), h' x y fun i hi => hxy i (mem_union_right _ hi)]

end LargeTrees.LongChains
