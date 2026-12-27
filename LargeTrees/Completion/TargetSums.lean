import LargeTrees.Completion.KernelSums
import LargeTrees.Completion.PositionSums

/-! D.3 §2. The pairing affects a first or last position only through
its own endpoint. The disjoint sum follows Completion.Tiling.IsPairing.total.
See also Graceful/PathPacking.lean on summing over disjoint families. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def labelInterior (a : Fin n) := ∑ j : Fin 4, prior (.label j.castSucc.succ) a
def diffInterior (d : Fin n) := ∑ j : Fin 5, prior (.inner j) d

variable {ω : Colouring n} {A : Finset (Pair n)}

theorem IsPairing.sum_ends {E : Finset (Fin n)} (ha : IsPairing E A) (F : Fin n → ℝ) :
    (∑ p ∈ A, (F p.1 + F p.2)) = ∑ a ∈ E, F a := by
  rw [← ha.cover,sum_biUnion ha.apart]
  exact sum_congr rfl (fun p hp => (sum_pair (ha.distinct p hp)).symm)

theorem label_positions (F : SliceValues n) (a : Fin n) :
    labelTotal F a = F (.label 0) a + ((∑ i : Fin 4, F (.label i.castSucc.succ) a) +
      F (.label 5) a) := by
  rw [labelTotal,Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  rfl

theorem label_target (q : ℝ) (ω : Colouring n) (p : Pair n) (a : Fin n) :
    labelTotal (targetAt q ω p) a = labelFactor q ω a *
      (boundaryMass a * lengthFactor q ω (gap p.1 a) +
       boundaryMass a * lengthFactor q ω (gap p.2 a) + labelInterior a) := by
  have hi : (∑ i : Fin 4, targetAt q ω p (.label i.castSucc.succ) a) =
      labelFactor q ω a * labelInterior a := by
    rw [labelInterior,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h₀ : i.castSucc.succ ≠ (0 : Fin 6) := by fin_cases i <;> decide
    have h₅ : i.castSucc.succ ≠ (5 : Fin 6) := by fin_cases i <;> decide
    simp [targetAt,restored,h₀,h₅]
  rw [label_positions,hi]
  simp only [targetAt,restored,last_eq_first,if_true,show (5 : Fin 6) ≠ 0 by decide,if_false]
  unfold boundaryMass
  ring

theorem edge_target (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) :
    edgeTotal p (targetAt q ω p) d = lengthFactor q ω d *
      ((∑ a ∈ neighbours p.1 d, boundaryMass a * labelFactor q ω a) +
       (∑ a ∈ neighbours p.2 d, boundaryMass a * labelFactor q ω a) + diffInterior d) := by
  rw [edgeTotal,mul_add,mul_add,mul_sum,mul_sum,diffInterior,mul_sum]
  congr 1
  · congr 1
    · refine sum_congr rfl fun a ha => ?_
      have he : gap p.1 a = d := (mem_filter.mp ha).2
      simp [targetAt,restored,he,boundaryMass]
      ring
    · refine sum_congr rfl fun a ha => ?_
      have he : gap p.2 a = d := (mem_filter.mp ha).2
      simp [targetAt,restored,he,last_eq_first]
      ring

theorem label_target_sum (q : ℝ) (ha : IsPairing (initE ω) A) (a : Fin n) :
    (∑ p ∈ A, labelTotal (targetAt q ω p) a) =
      labelFactor q ω a * (labelEnd q ω a + A.card * labelInterior a) := by
  simp_rw [label_target]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    ha.sum_ends (fun x => boundaryMass a * lengthFactor q ω (gap x a))]
  rfl

theorem edge_target_sum (q : ℝ) (ha : IsPairing (initE ω) A) (d : Fin n) :
    (∑ p ∈ A, edgeTotal p (targetAt q ω p) d) =
      lengthFactor q ω d * (lengthEnd q ω d + A.card * diffInterior d) := by
  simp_rw [edge_target]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    ha.sum_ends (fun x => ∑ a ∈ neighbours x d, boundaryMass a * labelFactor q ω a)]
  rfl

end LargeTrees.Completion
