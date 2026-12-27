import LargeTrees.Completion.FreeBags

/-! D.3 §3. Resolve the three grades and the orientation restrictions
of edited endpoint pairs. Both endpoint coordinates are disjoint from
the label resource. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {s : Slot n} {p r : Pair n} {d e : Fin n}
  {ω : Colouring n} {A : Finset (Pair n)} {U : Finset (Slot n)}

theorem pair_grade (p : Pair n) : grade (part (pair p)) = 2 := by rw [part]; split <;> rfl

theorem diff_grade (d : Fin n) : grade (part (diff d)) = 1 := by rw [part]; split <;> rfl

theorem pair_of_grade (h : grade (part s) = 2) : ∃ p, s = pair p := by
  cases s with
  | pair p => exact ⟨p,rfl⟩
  | pos x => simp [part,grade] at h
  | diff d => simp [diff_grade] at h

theorem diff_of_grade (h : grade (part s) = 1) : ∃ d, s = diff d := by
  cases s with
  | pair p => simp [pair_grade] at h
  | pos x => simp [part,grade] at h
  | diff d => exact ⟨d,rfl⟩

theorem pos_of_grade (h : grade (part s) = 0) : ∃ x, s = pos x := by
  cases s with
  | pair p => simp [pair_grade] at h
  | pos x => exact ⟨x,rfl⟩
  | diff d => simp [diff_grade] at h

theorem pair_parity_of_part (h : part (pair p) = part (pair r)) : oddPair p = oddPair r := by
  simp only [part,oddPair] at h ⊢
  split_ifs at h <;> first | contradiction | omega

theorem diff_parity_of_part (h : part (diff d) = part (diff e)) : oddLen d = oddLen e := by
  simp only [part,oddLen] at h ⊢
  split_ifs at h <;> first | contradiction | omega

theorem diff_part_of_parity (h : oddLen d = oddLen e) : part (diff d) = part (diff e) := by simp only [part,h]

theorem IsPairing.outside (ha : IsPairing (initE ω) A) (hp : pair p ∈ poolSlots ω A) :
    pos p.1 ∉ poolSlots ω A ∧ pos p.2 ∉ poolSlots ω A := by
  have ht := ha.ends ((pair_in_pool _ _ _).mp hp)
  rw [pos_in_pool,pos_in_pool]
  exact ⟨endpoint_not_internal ht.1,endpoint_not_internal ht.2⟩

theorem IsPairing.endpoints_apart (ha : IsPairing (initE ω) A) (hp : pair p ∈ poolSlots ω A)
    (hr : pair r ∈ poolSlots ω A) (hne : pair p ≠ pair r) :
    p.1 ≠ r.1 ∧ p.2 ≠ r.2 := by
  have hs : Separated (poolSlots ω A) := ha.separated
  exact ⟨fun h => hne (congrArg pair (hs p hp r hr (.inl h))),
    fun h => hne (congrArg pair (hs p hp r hr (.inr h)))⟩

theorem extras_distinct {k l : ℕ} {f : Fin k → Slot n} {g : Fin l → Slot n}
    {H : Bag n} (h : H + extras f + extras g ≤ bag U)
    (i : Fin k) (j : Fin l) : f i ≠ g j := two_units_ne (H:=H) (U:=U)
      ((add_le_add (add_le_add le_rfl (unit_le_extras f i)) (unit_le_extras g j)).trans h)

end LargeTrees.Completion
