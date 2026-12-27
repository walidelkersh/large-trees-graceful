import LargeTrees.Completion.Offsets

/-! D.3 §3. For a length switch the unused item is the label at
the other offset. The tag of a row recovers it by reflection in the
fourth interior label. Use the actual distances of path_frame. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def lengthTag : Tag n := fun x => diff (gap (x.2 1) (x.2 2))
def otherLength : Tag n := fun x =>
  diff (gap (x.2 1) (reflect (x.2 3) (x.2 3) (x.2 2)))

def lengthCore (H : Bag n) (z y : Fin n) :=
  H + unitSlot (pos z) + unitSlot (pos y)

def halfSlot (s v : Fin n) := unitSlot (diff (halfGap s v))

variable {s v p z y w : Fin n} {D : Bag n} {U : Finset (Slot n)}

theorem LengthShape.leg (h : LengthShape s v p z y w) (b : Outer n) :
    leg lengthTag otherLength (diff s) (diff v) (b.row p z w) (b.row p y w) := by
  have hm : w.val + w.val = z.val + y.val := by rw [h.mid,two_mul]
  refine ⟨congrArg diff h.left,?_,congrArg diff h.right,?_⟩
  · change diff (gap p (reflect w w z)) = diff v
    rw [reflect_eq hm,h.right]
  change diff (gap p (reflect w w y)) = diff s
  rw [reflect_eq (hm.trans (Nat.add_comm _ _)),h.left]

theorem one_extra (i : Slot n) : extras (fun _ : Fin 1 => i) = unitSlot i := rfl

theorem LengthShape.patch (h : LengthShape s v p z y w) (b : Outer n)
    (hc : lengthCore (D + halfSlot s v + unitSlot (diff s) + unitSlot (diff v)) z y +
      b.shell p w ≤ bag U) :
    HalfFits U 1 lengthTag otherLength (diff s) (diff v) D
      (b.row p z w) (b.row p y w) := by
  let B := lengthCore (b.shell p w + halfSlot s v) z y
  have hj : D + B + unitSlot (diff s) + unitSlot (diff v) ≤ bag U := by
    unfold B lengthCore
    unfold lengthCore at hc
    convert hc using 1
    ac_rfl
  refine ⟨h.leg b,B,⟨own_capacity hj,fun _ => pos y,fun _ => pos z,?_,?_,?_⟩,hj⟩
  · simp only [B,lengthCore,Outer.row,Outer.shell,path_frame,one_extra,h.left,h.height,halfSlot]
    ac_rfl
  · have hy := (midpoint_gap _ _ _ h.mid).symm.trans h.height
    simp only [B,lengthCore,Outer.row,Outer.shell,path_frame,one_extra,h.right,hy,halfSlot]
    ac_rfl
  intro _
  exact ⟨rfl,rfl,fun he => h.zy (Slot.pos.inj he.symm)⟩

end LargeTrees.Completion
