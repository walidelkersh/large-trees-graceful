import LargeTrees.Completion.LabelHalves

/-! D.3 §3. The common label pivot is a free central label.
Both reflected halves work for every such pivot. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {a c : ℝ} {s t u : Fin n} {U : Finset (Slot n)}
  {ω : Colouring n} {A : Finset (Pair n)}

theorem FreeAt.ne_two {i j l : Slot n} (h : FreeAt U (unitSlot i + unitSlot j) l) : i ≠ l ∧ j ≠ l := by
  have hh := h.2
  constructor <;> rintro rfl <;> simp [unitSlot] at hh

theorem Fans.label_pivots (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hs : PairSupply (poolSlots ω A) a)
    (ht : PairTests labelScan a n ω)
    (h₁ : pos s ∈ poolSlots ω A) (h₂ : pos t ∈ poolSlots ω A) (hne : pos s ≠ pos t) :
    Many (a*n) (PivotPlan (poolSlots ω A) 0 labelTag otherLabel (pos s) (pos t) a) := by
  have hh := two_units h₁ h₂ hne
  apply (hf _ ∅ 0 hh (by simp [amount_add,amount_unit]) (by simp)).map pos
  · exact fun _ _ _ _ he => Slot.pos.inj he
  rintro u ⟨hu,_,hfree,_⟩
  obtain ⟨hne₁,hne₂⟩ := hfree.ne_two
  refine ⟨0,0,by simp [amount,tally],by simpa using hfree.push hh,?_,?_⟩
  · exact hf.label_half ha hn hA hs ht hu (fun he => hne₁ (congrArg pos he))
  exact hf.label_half ha hn hA hs ht hu (fun he => hne₂ (congrArg pos he))

theorem Fans.label_lists (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hs : PairSupply (poolSlots ω A) a)
    (ht : PairTests labelScan a n ω) (h₁ : c ≤ a) (h₅ : c ≤ a^5) :
    HalfLists (poolSlots ω A) 0 0 labelTag otherLabel c := by
  intro i hi j hj he hk hne
  obtain ⟨s,rfl⟩ := pos_of_grade hk
  obtain ⟨t,rfl⟩ := pos_of_grade (he ▸ hk : grade (part j) = 0)
  exact pivot_lists (hf.label_pivots ha hn hA hs ht hi hj hne) (by decide)
    ha (by omega) h₁ h₅

end LargeTrees.Completion
