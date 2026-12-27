import LargeTrees.Completion.Tiling

/-! The five classes and the two count equations plus the parity equation.
The partition lemmas adapt Dumas Graceful/Profiles.lean. A bag may have
multiplicities before its final equality to a zero-one demand is established.
-/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

inductive Part
  | ep | op | label | ed | od
  deriving DecidableEq, Fintype

def part : Slot n → Part
  | pair p => if oddPair p = 0 then .ep else .op
  | pos _ => .label
  | diff d => if oddLen d = 0 then .ed else .od

abbrev Inventory := Part → ℕ
def marker (j : Part) (s : Slot n) : ℕ := if part s = j then 1 else 0
def inventory (X : Bag n) : Inventory := fun j => tally (marker j) X
def group (S : Finset (Slot n)) (j : Part) := S.filter fun s => part s = j
def profile (S : Finset (Slot n)) : Inventory := fun j => (group S j).card
def rows (v : Inventory) := v .ep + v .op
def total (v : Inventory) := rows v + v .label + (v .ed + v .od)

structure Balanced (v : Inventory) : Prop where
  positions : v .label = 6 * rows v
  lengths : v .ed + v .od = 7 * rows v
  parity : v .od % 2 = v .op % 2

variable {F S T : Finset (Slot n)} {v w : Inventory}

theorem inventory_add (H K : Bag n) : inventory (H+K) = inventory H + inventory K := by
  funext j
  exact tally_add _ _ _

theorem inventory_sum {I : Type} (s : Finset I) (f : I → Bag n) :
    inventory (∑ i ∈ s, f i) = ∑ i ∈ s, inventory (f i) := by
  funext j
  rw [sum_apply]
  exact tally_sum _ _ _

theorem inventory_unit (s : Slot n) (j : Part) : inventory (unitSlot s) j = marker j s := tally_unit _ _

theorem inventory_bag (S : Finset (Slot n)) : inventory (bag S) = profile S := by
  funext j
  simp only [inventory,tally_bag,marker,profile,group,card_filter]

theorem bag_groups (S : Finset (Slot n)) : ∑ j, bag (group S j) = bag S := by
  funext s
  rw [sum_apply]
  simp only [bag_apply,group,mem_filter]
  by_cases h : s ∈ S <;> simp [h]

theorem sum_profile (S : Finset (Slot n)) : ∑ j, profile S j = S.card := by
  simp only [profile,group,card_filter]
  rw [sum_comm]
  simp

theorem profile_union (h : Disjoint S T) : profile (S ∪ T) = profile S + profile T := by
  rw [← inventory_bag, ← inventory_bag, ← inventory_bag, bag_of_disjoint h, inventory_add]

theorem profile_mono (h : S ⊆ T) : profile S ≤ profile T := by
  intro j
  exact card_le_card (filter_subset_filter _ h)

theorem bag_sdiff_add (h : S ⊆ T) : bag (T \ S) + bag S = bag T := sum_sdiff h

theorem profile_sdiff_add (h : S ⊆ T) : profile (T \ S) + profile S = profile T := by
  rw [← inventory_bag, ← inventory_bag, ← inventory_bag, ← inventory_add, bag_sdiff_add h]

theorem inventory_parts (H : Bag n) :
    rows (inventory H) = tally (pairCount (fun _ => 1)) H ∧
    inventory H .label = tally (posCount (fun _ => 1)) H ∧
    inventory H .ed + inventory H .od = tally (diffCount (fun _ => 1)) H ∧
    inventory H .op = tally (pairCount oddPair) H ∧
    inventory H .od = tally (diffCount oddLen) H := by
  simp only [inventory,rows,tally,← sum_add_distrib]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro s _
  all_goals
    cases s with
    | pair p =>
      rcases Nat.mod_two_eq_zero_or_one (p.1.val+p.2.val) with h|h <;>
        simp [marker,part,pairCount,posCount,diffCount,oddPair,h]
    | pos x => simp [marker,part,pairCount,posCount,diffCount]
    | diff d =>
      rcases Nat.mod_two_eq_zero_or_one d.val with h|h <;>
        simp [marker,part,pairCount,posCount,diffCount,oddLen,h]

theorem marker_sum (s : Slot n) : marker .ep s + marker .op s + marker .label s +
    (marker .ed s + marker .od s) = 1 := by
  unfold marker
  cases part s <;> decide

theorem total_profile (S : Finset (Slot n)) : total (profile S) = S.card := by
  simp only [total,rows,profile,group,card_filter,← sum_add_distrib]
  refine Eq.trans (b:=∑ _ ∈ S, (1:ℕ)) ?_ (by simp)
  exact sum_congr rfl fun s _ => marker_sum s

theorem Balanced.total (h : Balanced v) : total v = 14 * rows v := by
  unfold LargeTrees.Completion.total
  rw [h.positions, h.lengths]
  omega

theorem Balanced.cancel (h : Balanced (v+w)) (k : Balanced w) : Balanced v := by
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases k with ⟨k₁,k₂,k₃⟩
  constructor <;> simp only [rows,Pi.add_apply] at * <;> omega

theorem Tiled.inventory_balanced {H : Bag n} (h : Tiled H) : Balanced (inventory H) := by
  obtain ⟨l,hl,hp,hd⟩ := h.shape
  obtain ⟨a,b,c,d,e⟩ := inventory_parts H
  constructor
  · rw [a,b,hl,hp]
  · rw [a,c,hl,hd]
  rw [e,d]
  exact h.parity

theorem Tiled.remainder {H : Bag n} (h : Tiled H) (he : inventory H = v + w) (hb : Balanced w) :
    Balanced v := by
  exact Balanced.cancel (he ▸ h.inventory_balanced) hb

theorem BalancedParity.profile {E P D : Finset (Fin n)} {A : Finset (Pair n)}
    (h : BalancedParity E A P D) (ha : IsPairing E A) :
    Balanced (profile (resources A P D)) := by
  obtain ⟨a,b,c,d,e⟩ := inventory_parts (demand A P D)
  rw [← inventory_bag, bag_resources]
  constructor
  · rw [a,b]
    simpa [demand_eq,tally_add,tally_sum,tally_unit,pairCount,posCount] using h.positions
  · rw [a,c]
    simpa [demand_eq,tally_add,tally_sum,tally_unit,pairCount,diffCount] using h.lengths
  rw [e,d]
  have hp := h.parity
  rw [ha.total] at hp
  simpa [demand_eq,tally_add,tally_sum,tally_unit,pairCount,diffCount,oddLen,oddPair,
    sum_mod_two] using hp

theorem rows_resources (A : Finset (Pair n)) (P D : Finset (Fin n)) :
    rows (profile (resources A P D)) = A.card := by
  rw [← inventory_bag,bag_resources,(inventory_parts _).1]
  simp [demand_eq,tally_add,tally_sum,tally_unit,pairCount]

theorem card_resources (A : Finset (Pair n)) (P D : Finset (Fin n)) :
    (resources A P D).card = A.card + P.card + D.card := by
  obtain ⟨a,b,c,-⟩ := inventory_parts (demand A P D)
  rw [← total_profile, ← inventory_bag, bag_resources, total, a,b,c]
  simp [demand_eq,tally_add,tally_sum,tally_unit,pairCount,posCount,diffCount]

end LargeTrees.Completion
