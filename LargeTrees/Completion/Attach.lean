import LargeTrees.Completion.Absorption

/-! D.3 §5. Adapted from Dumas, Graceful/Attach.lean. Instead of a fixed
role vector, we match bag entries one by one using equality of inventories.
When two entries coincide a through-row supplies an identity switch. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def Confined (U : Finset (Slot n)) (D : Bag n) := ∀ s, 0 < D s → s ∈ U

structure Stock (U : Finset (Slot n)) (m : Mode) (k : ℕ) : Prop where
  through : ∀ s ∈ U, Supply U k (Companion s)
  typed : ∀ t, active m t → Supply U k (Typed t)
  exchange : ∀ s ∈ U, ∀ t ∈ U, part s = part t → s ≠ t →
    Make U k 181 (fun H => Switch H s t)

def External (U : Finset (Slot n)) (m : Mode) (D : Bag n) :=
  Confined U D ∧ ∃ t, active m t ∧ inventory D = typeVec t

def Supports (U : Finset (Slot n)) (m : Mode) (j : Part) (D : Bag n) :=
  ∀ s ∈ U, part s = j → External U m (D + unitSlot s)

variable {U S : Finset (Slot n)} {m : Mode} {k : ℕ} {D : Bag n} {s t : Slot n}

theorem confined_bag (h : S ⊆ U) : Confined U (bag S) := by
  intro s hs
  rw [bag_apply] at hs
  by_cases he : s ∈ S
  · exact h he
  simp [he] at hs

theorem Confined.add_unit (h : Confined U D) (hs : s ∈ U) : Confined U (D + unitSlot s) := by
  intro t ht
  by_cases he : s = t
  · exact he ▸ hs
  apply h
  simpa [unitSlot,he] using ht

theorem same_inventory (h : part s = part t) : inventory (unitSlot s) = inventory (unitSlot t) := by
  funext j
  rw [inventory_unit,inventory_unit]
  simp only [marker,h]

theorem inventory_ge (D : Bag n) (s : Slot n) : D s ≤ inventory D (part s) := by
  have h := single_le_sum (f:=fun t => D t * marker (part s) t)
    (fun _ _ => Nat.zero_le _) (mem_univ s)
  simpa [inventory,tally,marker] using h

theorem inventory_zero (D : Bag n) (he : inventory D = 0) : D = 0 := by
  funext s
  have h := inventory_ge D s
  rw [he] at h
  exact Nat.eq_zero_of_le_zero h

theorem inventory_witness {j : Part} (h : 0 < inventory D j) :
    ∃ t, part t = j ∧ 0 < D t := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero
    (s:=univ) (f:=fun t => D t * marker j t) (ne_of_gt h)
  refine ⟨t,?_,?_⟩
  · by_contra he
    simp [marker,he] at ht
  exact Nat.pos_of_ne_zero (fun h₀ => ht (by simp [h₀]))

theorem split_unit (h : 0 < D s) : D = unitSlot s + (D - unitSlot s) := by
  funext t
  by_cases he : s = t
  · subst t
    simp [unitSlot]
    omega
  simp [unitSlot,he]

theorem Stock.switch (h : Stock U m k) (hs : s ∈ U) (ht : t ∈ U) (he : part s = part t) :
    Make U k 181 (fun H => Switch H s t) := by
  by_cases heq : s = t
  · subst t
    apply Make.weaken (k:=13) _ (by decide)
    apply (h.through s hs).make
    intro X _ hx
    have ht' : Tiled (bag X + unitSlot s) := by rw [add_comm]; exact hx.2.2
    exact ⟨hx.1.le,ht',ht'⟩
  exact h.exchange s hs t ht he heq

theorem Stock.trade (h : Stock U m k) (hs : S ⊆ U) (hd : Confined U D)
    (he : inventory (bag S) = inventory D) :
    Make U k (S.card*181) (fun H => Trade H (bag S) D) := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have h0 : inventory D = 0 := by
      rw [← he]
      funext j
      simp [inventory,bag,tally_zero]
    rw [inventory_zero D h0,card_empty,zero_mul]
    apply make_zero
    simp only [bag,sum_empty,Trade,add_zero]
    exact ⟨.empty,.empty⟩
  | @insert i S hi ih =>
    have hb : bag (insert i S) = unitSlot i + bag S := sum_insert hi
    rw [hb,inventory_add] at he
    have hpos : 0 < inventory D (part i) := by
      rw [← he,Pi.add_apply,inventory_unit]
      simp [marker]
    obtain ⟨t,ht,hp⟩ := inventory_witness hpos
    have hu : inventory (bag S) = inventory (D - unitSlot t) := by
      apply add_left_cancel (a:=inventory (unitSlot t))
      rw [same_inventory ht,he,← same_inventory ht,← inventory_add,← split_unit hp]
    have hc : Confined U (D - unitSlot t) := by
      intro x hx
      exact hd x (lt_of_lt_of_le hx (Nat.sub_le _ _))
    change insert i S ⊆ U at hs
    obtain ⟨hi',hs'⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_not_mem hi,add_mul,one_mul,add_comm (S.card*181)]
    apply (h.switch hi' (hd _ hp) ht.symm).seq
    intro A ha
    apply (ih hs' hc hu).map
    intro K hk
    rw [hb]
    have hg := Trade.add ha hk
    rwa [← split_unit hp] at hg

theorem Stock.attach (h : Stock U m k) (hd : External U m D) :
    Make U k 2548 (fun H => Flexible H D) := by
  obtain ⟨hc,t,ht,he⟩ := hd
  have h₀ : Make U k 14 (fun A => ∃ Y ⊆ U, Typed t Y ∧ A = bag Y) :=
    (h.typed t ht).make (fun Y hy hh => ⟨hh.card.le,Y,hy,hh,rfl⟩)
  change Make U k (14 + 14*181) _
  apply h₀.seq
  rintro _ ⟨Y,hy,hh,rfl⟩
  have hp := h.trade hy hc ((inventory_bag Y).trans (hh.1.trans he.symm))
  rw [hh.card] at hp
  apply hp.map
  intro K hk
  constructor
  · rw [add_comm]; exact hk.1
  convert hk.2.add hh.2 using 1
  ac_rfl

theorem profile_witness {j : Part} (h : 0 < profile S j) : ∃ s ∈ S, part s = j := by
  obtain ⟨s,hs⟩ := card_pos.mp h
  exact ⟨s,mem_filter.mp hs⟩

theorem bag_erase (h : s ∈ S) : bag (S.erase s) + unitSlot s = bag S := sum_erase_add _ unitSlot h

theorem Stock.left (h : Stock U m k) (j : Part) (hj : live m j) :
    Make U k 13 (Supports U m j) := by
  obtain ⟨t,ht,hp⟩ := type_exists m j hj
  apply (h.typed t ht).extract
  intro X hx hh
  rw [← hh.1] at hp
  obtain ⟨i,hi,hj'⟩ := profile_witness hp
  refine ⟨X.erase i,erase_subset _ _,by rw [card_erase_of_mem hi,hh.card],?_⟩
  intro s hs he
  refine ⟨(confined_bag ((erase_subset _ _).trans hx)).add_unit hs,t,ht,?_⟩
  rw [inventory_add,same_inventory (he.trans hj'.symm),← inventory_add,
    bag_erase hi,inventory_bag,hh.1]

end LargeTrees.Completion
