import LargeTrees.Completion.Prices

/-! D.3 §§3–4. Basic checks on multiplicities. Inclusion in the
zero-one inventory implies legality of each path occurring in the
expression. The bag/finite set conversion extends Graceful/Profiles. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def amount (H : Bag n) := tally (fun _ => 1) H
def worth (p : Price n) (H : Bag n) := ∑ s, (H s:ℝ)*p s
def extras {l : ℕ} (d : Fin l → Slot n) : Bag n := ∑ i, unitSlot (d i)

variable {U V : Finset (Slot n)} {z : Row n} {H K : Bag n} {s t : Slot n}
  {l : ℕ}

theorem unit_le_bag (s : Slot n) : unitSlot s ≤ bag U ↔ s ∈ U := by
  constructor
  · intro h
    have hh := h s
    by_contra hn
    simp [unitSlot,bag_apply,hn] at hh
  intro hs i
  by_cases hi : s = i
  · subst i
    simp [unitSlot,bag_apply,hs]
  simp [unitSlot,hi]

theorem bag_mono (hv : V ⊆ U) : bag V ≤ bag U := by
  intro s
  by_cases h : s ∈ V
  · simp [bag_apply,h,hv h]
  simp [bag_apply,h]

theorem extract_bag (h : H ≤ bag U) : ∃ X ⊆ U, bag X = H := by
  refine ⟨U.filter fun s => 0 < H s,filter_subset _ _,?_⟩
  funext s
  have he := h s
  rw [bag_apply] at he ⊢
  simp only [mem_filter]
  by_cases hm : s ∈ U
  · simp only [hm,if_true,true_and] at he ⊢
    split <;> omega
  simp only [hm,if_false,false_and] at he ⊢
  omega

theorem unit_unused (h : H + unitSlot s ≤ bag U) : H s = 0 := by
  have he := h s
  simp [bag_apply,unitSlot] at he
  split_ifs at he <;> omega

theorem extract_fresh (h : H + unitSlot s + unitSlot t ≤ bag U) (B : Finset (Slot n))
    (hb : U ⊆ V \ (B.erase s).erase t) : ∃ X, Fresh V B X ∧ bag X = H := by
  have h' : H + unitSlot s ≤ bag U := le_trans le_self_add h
  have h'' : H + unitSlot t ≤ bag U := by
    rw [add_right_comm] at h
    exact le_trans le_self_add h
  obtain ⟨X,hx,rfl⟩ := extract_bag (le_trans le_self_add h')
  refine ⟨X,⟨hx.trans (hb.trans sdiff_subset),disjoint_left.mpr ?_⟩,rfl⟩
  intro i hi hm
  have hi' : i ≠ s := by
    rintro rfl
    have hh := unit_unused h'
    simp [bag_apply,hm] at hh
  have hi'' : i ≠ t := by
    rintro rfl
    have hh := unit_unused h''
    simp [bag_apply,hm] at hh
  exact (mem_sdiff.mp (hb (hx hm))).2
    (mem_erase.mpr ⟨hi'',mem_erase.mpr ⟨hi',hi⟩⟩)

theorem units_le_bag {I : Type} [Fintype I] (f : I → Slot n) :
    (∑ i, unitSlot (f i)) ≤ bag U ↔ (∀ i, f i ∈ U) ∧ Injective f := by
  constructor
  · intro h
    constructor
    · intro i
      apply (unit_le_bag _).mp
      apply le_trans _ h
      exact single_le_sum (f:=fun i => unitSlot (f i)) (fun _ _ _ => Nat.zero_le _) (mem_univ i)
    intro i j he
    have hd := h (f j)
    simp only [sum_apply,unitSlot,← card_filter,bag_apply] at hd
    have hc : (univ.filter fun r => f r = f j).card ≤ 1 := hd.trans (by split <;> decide)
    exact card_le_one.mp hc i (mem_filter.mpr ⟨mem_univ _,he⟩)
      j (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  rintro ⟨hm,hi⟩
  have hh : univ.image f ⊆ U := image_subset_iff.mpr fun i _ => hm i
  simpa only [bag,sum_image hi.injOn] using bag_mono hh

theorem mem_paths_iff (z : Row n) : z ∈ paths U ↔ pathBag z.1 z.2 ≤ bag U := by
  rw [← entry_sum,units_le_bag]
  simp [paths,face,image_subset_iff]

theorem amount_add (H K : Bag n) : amount (H + K) = amount H + amount K := tally_add _ _ _

theorem amount_bag (X : Finset (Slot n)) : amount (bag X) = X.card := by simp [amount,tally_bag]

theorem amount_unit (s : Slot n) : amount (unitSlot s) = 1 := tally_unit _ _

theorem amount_path (z : Row n) : amount (pathBag z.1 z.2) = 14 := by simp [amount,tally_path]

theorem amount_extras (d : Fin l → Slot n) : amount (extras d) = l := by simp [amount,extras,tally_sum,tally_unit]

theorem worth_add (p : Price n) (H K : Bag n) : worth p (H+K) = worth p H + worth p K := by
  simp only [worth,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]

theorem worth_bag (p : Price n) (X : Finset (Slot n)) : worth p (bag X) = charge p X := by
  simp [worth,bag_apply,ite_mul,← sum_filter,charge]

theorem worth_unit (p : Price n) (s : Slot n) : worth p (unitSlot s) = p s := by simp [worth,unitSlot,ite_mul]

theorem worth_extras (p : Price n) (d : Fin l → Slot n) : worth p (extras d) = ∑ i, p (d i) := by
  simp only [worth,extras,sum_apply,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => worth_unit p (d i)

theorem unit_le_extras (d : Fin l → Slot n) (i : Fin l) : unitSlot (d i) ≤ extras d := single_le_sum (f:=fun j => unitSlot (d j)) (fun _ _ _ => Nat.zero_le _) (mem_univ i)

end LargeTrees.Completion
