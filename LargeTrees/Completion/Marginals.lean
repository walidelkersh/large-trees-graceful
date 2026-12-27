import LargeTrees.Completion.TargetSums

/-! D.3 §2. Normalize the six and seven contributions by the
actual probabilities of the three-colour experiment. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {ω : Colouring n} {q : ℝ} {d a : Fin n}

theorem pProb_split (q : ℝ) (a : Fin n) :
    pProb q a = 2*(q*n)*boundaryMass a + (q*n)*labelInterior a := by
  simp only [pProb,← prior_label]
  change q * n * labelTotal prior a = _
  rw [label_positions,last_eq_first]
  unfold labelInterior boundaryMass
  ring

theorem dProb_split (q : ℝ) (hd : d ∈ lengthSet n) :
    dProb q d = 2*(q*n)*endMarginal 0 d + (q*n)*diffInterior d := by
  simp only [dProb,if_pos hd,end_reversal,← prior_inner,diffInterior]
  ring

theorem labelInterior_bounds (hn : 20 ≤ n) (a : Fin n) :
    0 ≤ labelInterior a ∧ n * labelInterior a ≤ 640 := by
  have h (i : Fin 4) := prior_label_bounds hn (i.castSucc.succ) a
  unfold labelInterior
  refine ⟨sum_nonneg (fun i _ => (h i).1),?_⟩
  rw [mul_sum]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => (h i).2)).trans (by norm_num [nsmul_eq_mul])

theorem diffInterior_bounds (hn : 20 ≤ n) (d : Fin n) :
    0 ≤ diffInterior d ∧ n * diffInterior d ≤ 640 := by
  have h (i : Fin 5) := prior_inner_bounds hn i d
  unfold diffInterior
  refine ⟨sum_nonneg (fun i _ => (h i).1),?_⟩
  rw [mul_sum]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => (h i).2)).trans (by norm_num [nsmul_eq_mul])

theorem label_unit (hn : 20 ≤ n) (hq : 0 < q) (ha : a ∈ initP ω) :
    labelFactor q ω a * pProb q a = 1 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < q/20^5) (pProb_bounds hn hq a).1
  rw [labelFactor,factor,if_pos (mem_filter.mp ha).2]
  exact inv_mul_cancel₀ hp.ne'

theorem length_unit (hn : 20 ≤ n) (hq : 0 < q) (hd : d ∈ initD ω) :
    lengthFactor q ω d * dProb q d = 1 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < q/20^5)
    (dProb_bounds hn hq (mem_filter.mp hd).1).1
  rw [lengthFactor,factor,if_pos (mem_filter.mp hd).2]
  exact inv_mul_cancel₀ hp.ne'

end LargeTrees.Completion
