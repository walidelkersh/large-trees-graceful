import LargeTrees.Completion.ActualLoads
import LargeTrees.Completion.Reversal

/-! D.3 §2. The position sums count every occurrence, with the
two boundary distances read as fibres of the adjacent label.
Compare Graceful/LocalLoads.query_load. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

abbrev SliceValues (n : ℕ) := Focus → Fin n → ℝ

def labelTotal (F : SliceValues n) (a : Fin n) := ∑ i : Fin 6, F (.label i) a
def edgeTotal (p : Pair n) (F : SliceValues n) (d : Fin n) :=
  (∑ a ∈ neighbours p.1 d, F (.label 0) a) +
  (∑ a ∈ neighbours p.2 d, F (.label 5) a) +
  ∑ i : Fin 5, F (.inner i) d

def slotSum (q : ℝ) (ω : Colouring n) (p : Pair n) (s : Slot n) :=
  ∑ x ∈ Omega n, realized q ω p x * pathBag p x s
def edgeSum (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) (e : Fin 7) :=
  ∑ x ∈ (Omega n).filter (fun x => edge p x e = d), realized q ω p x

variable {q : ℝ} {ω : Colouring n} {A : Finset (Pair n)} {p : Pair n}

theorem total_pair (q : ℝ) (ω : Colouring n) (hp : p ∈ A) :
    totalLoad q ω A (pair p) = ∑ x ∈ Omega n, realized q ω p x := by
  unfold totalLoad
  rw [sum_eq_single_of_mem p hp]
  · simp [pathBag,unitSlot,sum_apply]
  intro r _ hne
  simp [pathBag,unitSlot,sum_apply,hne]

theorem slot_label (q : ℝ) (ω : Colouring n) (p : Pair n) (a : Fin n) :
    slotSum q ω p (pos a) = labelTotal (loadAt q ω p) a := by
  simp only [slotSum,pathBag,Pi.add_apply,sum_apply,unitSlot,Slot.pos.injEq,
    Slot.diff.injEq,reduceCtorEq,if_false,sum_const_zero,zero_add,add_zero,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  unfold labelTotal loadAt
  exact sum_congr rfl fun i _ => by rw [choices_label,hits,sum_filter]

theorem slot_edges (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) :
    slotSum q ω p (diff d) = ∑ e, edgeSum q ω p d e := by
  simp only [slotSum,pathBag,Pi.add_apply,sum_apply,unitSlot,Slot.pos.injEq,
    Slot.diff.injEq,reduceCtorEq,if_false,sum_const_zero,zero_add,add_zero,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [edgeSum,sum_filter]

theorem boundary_sum (q : ℝ) (ω : Colouring n) (p : Pair n) (d a : Fin n) (i : Fin 6) :
    (∑ y ∈ neighbours a d, loadAt q ω p (.label i) y) =
    ∑ x ∈ (Omega n).filter (fun x => gap a (x i) = d), realized q ω p x := by
  simp only [loadAt,choices_label,hits]
  simpa [neighbours] using sum_fiberwise_eq_sum_filter (Omega n) (neighbours a d)
    (fun x => x i) (realized q ω p)

theorem edge_first (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) :
    edgeSum q ω p d 0 = ∑ x ∈ neighbours p.1 d, loadAt q ω p (.label 0) x := by rw [boundary_sum]; rfl

theorem edge_last (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) :
    edgeSum q ω p d 6 = ∑ x ∈ neighbours p.2 d, loadAt q ω p (.label 5) x := by
  rw [boundary_sum,edgeSum]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro x _
  change gap (x 5) p.2 = d ↔ _
  rw [gap_symm]

theorem edge_inner (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) (i : Fin 5) :
    edgeSum q ω p d i.castSucc.succ = loadAt q ω p (.inner i) d := by
  simp only [edgeSum,inner_edge,loadAt,choices_inner,hits]

theorem slot_diff (q : ℝ) (ω : Colouring n) (p : Pair n) (d : Fin n) :
    slotSum q ω p (diff d) = edgeTotal p (loadAt q ω p) d := by
  rw [slot_edges,Fin.sum_univ_succ,Fin.sum_univ_castSucc,edge_first]
  change _ + (_ + edgeSum q ω p d 6) = _
  rw [edge_last]
  simp only [edge_inner,edgeTotal]
  ring

end LargeTrees.Completion
