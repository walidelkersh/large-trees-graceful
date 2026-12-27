import LargeTrees.Completion.Slices

/-! D.3 §2, the common boundary kernel. Reversing the whole
uncoloured six-tuple preserves every distance restriction. The end
length marginal then disintegrates over the first interior label. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def backwards (x : Inside n) : Inside n := fun i => x i.rev
def boundaryMass (a : Fin n) := prior (.label 0) a
def neighbours (a d : Fin n) := univ.filter fun x => gap a x = d

variable {p : Pair n} {x : Inside n} {a d : Fin n}

theorem backwards_twice (x : Inside n) : backwards (backwards x) = x := by funext i; simp [backwards]

theorem backwards_mem (hx : x ∈ Omega n) : backwards x ∈ Omega n := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  have h := (mem_filter.mp hx).2 i.rev
  simpa only [backwards,Fin.rev_castSucc,Fin.rev_succ,gap_symm (x i.rev.castSucc)] using h

theorem choices_label (i : Fin 6) (a : Fin n) :
    choices (.label i) a = hits (fun x => x i) a := by ext; simp [choices,hits,window,datum]

theorem choices_inner (i : Fin 5) (d : Fin n) :
    choices (.inner i) d = hits (fun x => gap (x i.castSucc) (x i.succ)) d := by ext; simp [choices,hits,window,datum]

theorem prior_label (i : Fin 6) (a : Fin n) :
    prior (.label i) a = marginal (fun x => x i) a := by rw [prior,choices_label];rfl

theorem prior_inner (i : Fin 5) (d : Fin n) :
    prior (.inner i) d = marginal (fun x => gap (x i.castSucc) (x i.succ)) d := by rw [prior,choices_inner];rfl

theorem last_eq_first (a : Fin n) : prior (.label 5) a = boundaryMass a := by
  rw [boundaryMass,prior,prior,choices_label,choices_label]
  congr 2
  apply card_bij' (fun x _ => backwards x) (fun x _ => backwards x)
  · intro x hx
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨backwards_mem hm,ha⟩
  · intro x hx
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨backwards_mem hm,ha⟩
  · exact fun _ _ => backwards_twice _
  exact fun _ _ => backwards_twice _

theorem prior_label_bounds (hn : 20 ≤ n) (i : Fin 6) (a : Fin n) :
    0 ≤ prior (.label i) a ∧ n * prior (.label i) a ≤ 128 := by
  rw [prior_label]
  exact ⟨marginal_nonneg _ _,marginal_upper hn ((pos_upper i a).trans (by omega))⟩

theorem prior_inner_bounds (hn : 20 ≤ n) (i : Fin 5) (d : Fin n) :
    0 ≤ prior (.inner i) d ∧ n * prior (.inner i) d ≤ 128 := by
  rw [prior_inner]
  exact ⟨marginal_nonneg _ _,marginal_upper hn (mid_upper i d)⟩

theorem boundary_disintegration (i : Fin 6) (a d : Fin n) :
    (∑ x ∈ neighbours a d, prior (.label i) x) =
      marginal (fun w => gap a (w i)) d := by
  have he : (∑ x ∈ neighbours a d, (hits (fun w => w i) x).card) =
      (hits (fun w => gap a (w i)) d).card := by
    simpa [neighbours,hits] using sum_fiberwise_eq_sum_filter (Omega n)
      (neighbours a d) (fun w => w i) (fun _ => (1:ℕ))
  change (∑ x ∈ neighbours a d, prior (.label i) x) =
    ((hits (fun w => gap a (w i)) d).card:ℝ)/(Omega n).card
  rw [← he,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun x _ => by rw [prior,choices_label,div_eq_mul_inv]

theorem end_reversal (d : Fin n) : endMarginal 5 d = endMarginal 0 d := by
  unfold endMarginal
  simp only [← boundary_disintegration,last_eq_first,boundaryMass]

theorem neighbours_le (a d : Fin n) : (neighbours a d).card ≤ 2 := by
  let s := fun x : Fin n => decide (a ≤ x)
  have hi : Set.InjOn s (neighbours a d) := by
    intro x hx y hy he
    have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hr := RandomTree.Placement.oriented hh he
    exact Fin.ext (by omega)
  exact (card_code s hi).trans (by decide)

end LargeTrees.Completion
