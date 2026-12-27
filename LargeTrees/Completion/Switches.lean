import Graceful.Switches
import LargeTrees.Completion.Tiling

/-! D.3 §3 and §5. Additive identities only. The budget of fresh resources
is separate. Adapted from Dumas Graceful/Switches, Switch.chain,
middle_switch and flexible_of_switches. The changed length and endpoint
steps here also pay for one and two changes of other slots respectively.
-/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def Trade (H X Y : Bag n) := Tiled (H + X) ∧ Tiled (H + Y)
def Switch (H : Bag n) (s t : Slot n) := Trade H (unitSlot s) (unitSlot t)
def Flexible (H U : Bag n) := Tiled H ∧ Tiled (H + U)

def frame (p : Pair n) (a z w c d : Fin n) : Bag n :=
  unitSlot (pair p) + unitSlot (pos a) + unitSlot (pos z) + unitSlot (pos w) +
    unitSlot (pos c) + unitSlot (pos d) + unitSlot (diff (gap p.1 a)) +
    unitSlot (diff (gap a z)) + unitSlot (diff (gap w c)) +
    unitSlot (diff (gap c d)) + unitSlot (diff (gap d p.2))

def middle (x : Inside n) : Bag n :=
  (∑ i, unitSlot (pos (x i))) +
    ∑ i : Fin 5, unitSlot (diff (gap (x i.castSucc) (x i.succ)))

def ends (p : Pair n) (x : Inside n) : Bag n :=
  unitSlot (diff (gap p.1 (x 0))) + unitSlot (diff (gap (x 5) p.2))

variable {H K X Y U V : Bag n} {s t u : Slot n}

theorem Switch.symm (h : Switch H s t) : Switch H t s := ⟨h.2,h.1⟩

theorem Switch.chain (h : Switch H s t) (k : Switch K t u) :
    Switch (H + K + unitSlot t) s u := by
  constructor
  · convert h.1.add k.1 using 1
    ac_rfl
  · convert h.2.add k.2 using 1
    ac_rfl

theorem Trade.add (h : Trade H X Y) (k : Trade K U V) : Trade (H + K) (X + U) (Y + V) := by
  constructor
  · convert h.1.add k.1 using 1
    ac_rfl
  · convert h.2.add k.2 using 1
    ac_rfl

theorem gap_symm (a b : Fin n) : gap a b = gap b a := Fin.ext (RandomTree.dist_symm _ _)

theorem path_frame (p : Pair n) (a z b w c d : Fin n) :
    pathBag p ![a,z,b,w,c,d] = frame p a z w c d +
      unitSlot (pos b) + unitSlot (diff (gap z b)) + unitSlot (diff (gap b w)) := by
  simp only [pathBag, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change unitSlot (pair p) + (unitSlot (pos a) + (unitSlot (pos z) + (unitSlot (pos b) +
    (unitSlot (pos w) + (unitSlot (pos c) + unitSlot (pos d)))))) +
    (unitSlot (diff (gap p.1 a)) + (unitSlot (diff (gap a z)) +
    (unitSlot (diff (gap z b)) + (unitSlot (diff (gap b w)) +
    (unitSlot (diff (gap w c)) + (unitSlot (diff (gap c d)) +
      unitSlot (diff (gap d p.2)))))))) = _
  unfold frame
  ac_rfl

theorem cross_gap (z s u w : Fin n) (h : z.val + w.val = s.val + u.val) :
    gap z u = gap s w ∧ gap u w = gap z s := by
  constructor <;> apply Fin.ext <;>
    simp only [gap, RandomTree.Placement.length, RandomTree.distLabel] <;> omega

theorem midpoint_gap (z z' w : Fin n) (h : z.val + z'.val = 2*w.val) : gap z w = gap z' w := by
  apply Fin.ext
  simp only [gap, RandomTree.Placement.length, RandomTree.distLabel]
  omega

theorem path_ends (p : Pair n) (x : Inside n) :
    pathBag p x = middle x + unitSlot (pair p) + ends p x := by
  simp only [pathBag, middle, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change unitSlot (pair p) + (unitSlot (pos (x 0)) + (unitSlot (pos (x 1)) +
    (unitSlot (pos (x 2)) + (unitSlot (pos (x 3)) + (unitSlot (pos (x 4)) + unitSlot (pos (x 5))))))) +
    (unitSlot (diff (gap p.1 (x 0))) + (unitSlot (diff (gap (x 0) (x 1))) +
    (unitSlot (diff (gap (x 1) (x 2))) + (unitSlot (diff (gap (x 2) (x 3))) +
    (unitSlot (diff (gap (x 3) (x 4))) + (unitSlot (diff (gap (x 4) (x 5))) +
      unitSlot (diff (gap (x 5) p.2)))))))) = _
  change unitSlot (pair p) + _ + _ =
    (unitSlot (pos (x 0)) + (unitSlot (pos (x 1)) + (unitSlot (pos (x 2)) +
     (unitSlot (pos (x 3)) + (unitSlot (pos (x 4)) + unitSlot (pos (x 5))))))) +
    (unitSlot (diff (gap (x 0) (x 1))) + (unitSlot (diff (gap (x 1) (x 2))) +
    (unitSlot (diff (gap (x 2) (x 3))) + (unitSlot (diff (gap (x 3) (x 4))) +
      unitSlot (diff (gap (x 4) (x 5))))))) + unitSlot (pair p) + ends p x
  unfold ends
  ac_rfl

theorem ends_match (p r : Pair n) (x : Inside n) (h : oddPair p = oddPair r)
    (hp : oddLen (gap p.1 (x 0)) ≠ oddLen (gap (x 5) p.2)) :
    (oddLen (gap p.1 (x 0)) = oddLen (gap r.1 (x 0)) ∧
     oddLen (gap (x 5) p.2) = oddLen (gap (x 5) r.2)) ∨
    (oddLen (gap p.1 (x 0)) = oddLen (gap (x 5) r.2) ∧
     oddLen (gap (x 5) p.2) = oddLen (gap r.1 (x 0))) := by
  simp only [gap_parity, oddPair] at h hp ⊢
  omega

theorem offset_gap (y z v : Fin n) (h : y.val + v.val = z.val) : gap y z = v := by
  apply Fin.ext
  simp only [gap, RandomTree.Placement.length, RandomTree.distLabel]
  omega

end LargeTrees.Completion
