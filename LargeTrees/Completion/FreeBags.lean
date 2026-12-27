import LargeTrees.Completion.FreshSites

/-! D.3 §3. Append distinct choices to the current partial
inventory. These calculations use the pointwise bag convention of
Graceful/Profiles.bag_apply. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {U : Finset (Slot n)} {H : Bag n} {s t : Slot n}
  {ω : Colouring n} {A : Finset (Pair n)} {x d : Fin n} {p : Pair n}

theorem FreeAt.push (hs : FreeAt U H s) (hh : H ≤ bag U) : H + unitSlot s ≤ bag U := by
  intro t
  by_cases h : s = t
  · subst t
    simp [unitSlot,hs.2,bag_apply,hs.1]
  simpa [unitSlot,h] using hh t

theorem FreeAt.after (hs : FreeAt U H s) (ht : t ≠ s) : FreeAt U (H + unitSlot t) s := ⟨hs.1,by simp [unitSlot,hs.2,ht]⟩

theorem two_units (hs : s ∈ U) (ht : t ∈ U) (hne : s ≠ t) : unitSlot s + unitSlot t ≤ bag U := by
  have hf : FreeAt U (unitSlot s) t := ⟨ht,by simp [unitSlot,hne]⟩
  exact hf.push ((unit_le_bag s).mpr hs)

theorem two_units_ne (h : H + unitSlot s + unitSlot t ≤ bag U) : s ≠ t := by
  rintro rfl
  have hx := unit_unused h
  simp [unitSlot] at hx

theorem push_units {I : Type} (S : Finset I) (f : I → Slot n)
    (hh : H ≤ bag U) (hf : ∀ i ∈ S, FreeAt U H (f i)) (hi : Set.InjOn f S) :
    H + ∑ i ∈ S, unitSlot (f i) ≤ bag U := by
  rw [← sum_image hi]
  change H + bag (S.image f) ≤ bag U
  intro s
  by_cases hs : s ∈ S.image f
  · obtain ⟨i,hm,rfl⟩ := mem_image.mp hs
    simp [bag_apply,mem_image_of_mem f hm,(hf i hm).1,(hf i hm).2]
  simpa [bag_apply,hs] using hh s

theorem amount_units {I : Type} (S : Finset I) (f : I → Slot n) :
    amount (∑ i ∈ S, unitSlot (f i)) = S.card := by simp [amount,tally_sum,tally_unit]

theorem pair_in_pool (ω : Colouring n) (A : Finset (Pair n)) (p : Pair n) :
    pair p ∈ poolSlots ω A ↔ p ∈ A := by simp [poolSlots,resources]

theorem pos_in_pool (ω : Colouring n) (A : Finset (Pair n)) (x : Fin n) :
    pos x ∈ poolSlots ω A ↔ x ∈ initP ω := by simp [poolSlots,resources]

theorem diff_in_pool (ω : Colouring n) (A : Finset (Pair n)) (d : Fin n) :
    diff d ∈ poolSlots ω A ↔ d ∈ initD ω := by simp [poolSlots,resources]

end LargeTrees.Completion
