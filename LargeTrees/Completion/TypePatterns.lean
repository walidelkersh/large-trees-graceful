import LargeTrees.Completion.PairPatch

/-! D.3 §§2 and 4. A prescribed sequence of bits realizes each
of the four row types. Compute the five counts on the finite bit
sequence, then transfer them to the actual edge differences.
The inventory convention follows Graceful/Profiles.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def formPart : Form → Part
  | .e0 | .e2 => .ep
  | .o1 | .o3 => .op

def typeBits (t : Form) (j : Fin 2) (i : Fin 6) :=
  if i = 0 ∧ (t = .e2 ∨ t = .o3) then opposite j else j

def bitWalk (j k : Fin 2) (v : Fin 6 → Fin 2) : Fin 8 → Fin 2 :=
  ![j,v 0,v 1,v 2,v 3,v 4,v 5,k]

def pairPart (j k : Fin 2) : Part := if j = k then .ep else .op
def edgePart (j k : Fin 2) : Part := if j = k then .ed else .od

def bitInventory (j k : Fin 2) (v : Fin 6 → Fin 2) (b : Part) : ℕ :=
  (if pairPart j k = b then 1 else 0) +
    (∑ _i : Fin 6, if Part.label = b then 1 else 0) +
    ∑ i : Fin 7, if edgePart (bitWalk j k v i.castSucc) (bitWalk j k v i.succ) = b then 1 else 0

variable {p : Pair n} {x : Inside n} {v : Fin 6 → Fin 2} {t : Form} {U : Finset (Slot n)}

theorem pairPart_eq (p : Pair n) : part (pair p) = pairPart (bit p.1) (bit p.2) := by
  have hh : oddPair p = 0 ↔ bit p.1 = bit p.2 := by
    unfold oddPair
    rw [Fin.ext_iff]
    simp only [bit]
    omega
  simp only [part,pairPart,hh]

theorem edgePart_eq (a b : Fin n) : part (diff (gap a b)) = edgePart (bit a) (bit b) := by
  have hh : oddLen (gap a b) = 0 ↔ bit a = bit b := by
    rw [gap_parity,Fin.ext_iff]
    simp only [bit]
    omega
  simp only [part,edgePart,hh]

theorem bit_vertices (p : Pair n) (hv : ∀ i, bit (x i) = v i) (i : Fin 8) :
    bit (vertices p x i) = bitWalk (bit p.1) (bit p.2) v i := by
  rw [← funext hv]
  fin_cases i <;> rfl

theorem bit_inventory (p : Pair n) (hv : ∀ i, bit (x i) = v i) :
    inventory (pathBag p x) = bitInventory (bit p.1) (bit p.2) v := by
  funext b
  simp only [inventory,tally_path,marker,pairPart_eq,edge,edgePart_eq,bit_vertices p hv]
  rfl

theorem type_certificate : ∀ (j k : Fin 2) (t : Form) (b : Part), pairPart j k = formPart t →
    bitInventory j k (typeBits t j) b = typeVec t b := by decide

theorem mem_type_pattern (hp : part (pair p) = formPart t) (hv : ∀ i, bit (x i) = typeBits t (bit p.1) i)
    (hx : (p,x) ∈ paths U) : (p,x) ∈ typeRows U t := by
  refine mem_filter.mpr ⟨hx,?_⟩
  rw [← inventory_bag,face_bag _ (mem_filter.mp hx).2.2]
  change inventory (pathBag p x) = _
  rw [bit_inventory p hv]
  rw [pairPart_eq] at hp
  exact funext fun b => type_certificate _ _ t b hp

end LargeTrees.Completion
