import LargeTrees.Completion.CommonPivots

/-! D.3 §3. Recover the two alternative labels from either
state by reflection. The partial function is given a total default
outside the range. Every application proves the range condition.
Use Completion.Switches.cross_gap on the actual distances. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def asIndex (fallback : Fin n) (v : ℕ) : Fin n :=
  if h : v < n then ⟨v,h⟩ else fallback

def reflect (s u z : Fin n) := asIndex z (s.val + u.val - z.val)

def labelTag : Tag n := fun x => pos (x.2 2)
def otherLabel : Tag n := fun x => pos (reflect (x.2 1) (x.2 3) (x.2 2))

def labelCore (H : Bag n) (s u z : Fin n) :=
  H + unitSlot (diff (gap s z)) + unitSlot (diff (gap u z))

variable {U : Finset (Slot n)} {D : Bag n} {s u z w : Fin n}

theorem asIndex_val (fallback : Fin n) {v : ℕ} (h : v < n) : (asIndex fallback v).val = v := by simp [asIndex,h]

theorem reflect_eq (h : z.val + w.val = s.val + u.val) : reflect z w s = u := by
  apply Fin.ext
  rw [reflect,asIndex_val _ (by omega)]
  omega

theorem label_leg (b : Outer n) (h : z.val + w.val = s.val + u.val) :
    leg labelTag otherLabel (pos s) (pos u) (b.row z s w) (b.row z u w) := by
  refine ⟨rfl,?_,rfl,?_⟩
  · exact congrArg pos (reflect_eq h)
  exact congrArg pos (reflect_eq (h.trans (Nat.add_comm _ _)))

theorem label_patch (b : Outer n) (h : z.val + w.val = s.val + u.val)
    (hc : labelCore (D + unitSlot (pos s) + unitSlot (pos u)) s u z +
      b.shell z w ≤ bag U) :
    HalfFits U 0 labelTag otherLabel (pos s) (pos u) D
      (b.row z s w) (b.row z u w) := by
  let B := labelCore (b.shell z w) s u z
  have hj : D + B + unitSlot (pos s) + unitSlot (pos u) ≤ bag U := by
    unfold B labelCore
    unfold labelCore at hc
    convert hc using 1
    ac_rfl
  refine ⟨label_leg b h,B,⟨own_capacity hj,Fin.elim0,Fin.elim0,?_,?_,fun i => i.elim0⟩,hj⟩
  · have he : gap s w = gap u z := (cross_gap _ _ _ _ h).1.symm.trans (gap_symm z u)
    simp only [B,labelCore,Outer.row,Outer.shell,path_frame,extras,univ_eq_empty,sum_empty,
      add_zero,he,gap_symm z s]
    ac_rfl
  have he : gap u w = gap s z := (cross_gap _ _ _ _ h).2.trans (gap_symm z s)
  simp only [B,labelCore,Outer.row,Outer.shell,path_frame,extras,univ_eq_empty,sum_empty,
    add_zero,he,gap_symm z u]
  ac_rfl

end LargeTrees.Completion
