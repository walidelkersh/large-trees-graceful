import LargeTrees.LongChains.Lengths.BlockDistances
import LargeTrees.LongChains.Placement.SecondMoments
import LargeTrees.Place.Offsets

/-!
# Classes 3/4: loads of a random block pattern

A row is a random pattern (`pos ω v` is the block of vertex `v`) with independent uniform offsets inside the blocks. Its label load is constant on
blocks, and its length load is the interpolation of the masses of the block differences.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Weight of a block difference: two labels of one block are counted in both orders. -/
def dbl (D : ℕ) : ℝ := if D = 0 then 2 else 1

theorem card_bpairs_all (b i j : ℕ) {d : ℕ} (hd : 1 ≤ d) : ((bpairs b i j d).card : ℝ) = dbl (Nat.dist i j) * tent b (Nat.dist i j) d := by
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : Nat.dist i (i+D+1) = D+1 := by unfold Nat.dist; omega
    rw [e, dbl, if_neg (by omega), one_mul, add_assoc, card_bpairs b i d (by omega)]
  · subst h
    rw [Nat.dist_self, dbl, if_pos rfl, card_bpairs_self b i hd]; push_cast; ring
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : Nat.dist (j+D+1) j = D+1 := by unfold Nat.dist; omega
    rw [e, dbl, if_neg (by omega), one_mul, bpairs_comm, add_assoc, card_bpairs b j d (by omega)]

variable {b : ℕ} (hb : 0 < b)

/-- Two independent offsets. -/
theorem mean_dist (i j : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    mean (Place.unif b hb) (fun r => mean (Place.unif b hb) fun r' => ch (Nat.dist (i*b+r) (j*b+r') = d)) = dbl (Nat.dist i j) * tent b (Nat.dist i j) d / b^2 := by
  have h1 : ((bpairs b i j d).card : ℝ) = ∑ r : Fin b, ∑ r' : Fin b, ch (Nat.dist (i*b+r) (j*b+r') = d) := by
    rw [bpairs, card_filter, Nat.cast_sum, sum_product, blk, blk, sum_Ico_eq_sum_range, show (i+1)*b - i*b = b by rw [add_mul, one_mul, Nat.add_sub_cancel_left],
      ← Fin.sum_univ_eq_sum_range (fun r => ∑ y ∈ Ico (j*b) ((j+1)*b), ((if Nat.dist (i*b+r) y = d then 1 else 0 : ℕ) : ℝ))]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_Ico_eq_sum_range, show (j+1)*b - j*b = b by rw [add_mul, one_mul, Nat.add_sub_cancel_left],
      ← Fin.sum_univ_eq_sum_range (fun r' => ((if Nat.dist (i*b+r) (j*b+r') = d then 1 else 0 : ℕ) : ℝ))]
    exact sum_congr rfl fun r' _ => by unfold ch; split <;> simp
  rw [← card_bpairs_all b i j hd, h1]
  simp only [mean, Place.unif, ← mul_sum]
  ring

/-- One offset. -/
theorem mean_lab (i x : ℕ) : mean (Place.unif b hb) (fun r => ch (i*b + r = x)) = ch (i = x/b) / b := by
  have h1 : ∑ r : Fin b, ch (i*b + r = x) = ch (i = x/b) := by
    by_cases h : i = x/b
    · rw [ch_of h, sum_eq_single (⟨x % b, Nat.mod_lt _ hb⟩ : Fin b)]
      · exact ch_of (by rw [h, mul_comm]; exact Nat.div_add_mod x b)
      · intro r _ hr
        refine ch_not fun h' => hr (Fin.ext ?_)
        show (r:ℕ) = x % b
        rw [← h', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      · intro h'; exact absurd (mem_univ _) h'
    · rw [ch_not h]
      refine sum_eq_zero fun r _ => ch_not fun h' => h ?_
      rw [← h', mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.2, add_zero]
  simp only [mean, Place.unif, ← mul_sum, h1]; ring

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] (p : Law Ω) (pos : Ω → V → ℕ)

end LargeTrees.LongChains
