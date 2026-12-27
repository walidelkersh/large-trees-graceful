import LargeTrees.Completion.LabelScan

/-! D.3 §3. The label half reserves no distance in advance.
Apply the simultaneous estimate only after fixing the other
obstacles, then add the common frame. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {a : ℝ} {s t u z : Fin n} {H : Bag n} {U : Finset (Slot n)}
  {ω : Colouring n} {A : Finset (Pair n)}

theorem push_four {i j k l : Slot n} (hh : H ≤ bag U) (hi : FreeAt U H i) (hj : FreeAt U H j)
    (hk : FreeAt U H k) (hl : FreeAt U H l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    H + unitSlot i + unitSlot j + unitSlot k + unitSlot l ≤ bag U := by
  have h₁ := hi.push hh
  have h₂ := (hj.after hij).push h₁
  have h₃ := ((hk.after hik).after hjk).push h₂
  exact (((hl.after hil).after hjl).after hkl).push h₃

theorem label_requests (hn : 200 ≤ n) (hu : u ∈ centralSet n) (hne : s ≠ u)
    (hz : z ∈ labelBand s u) (hh : H ≤ bag U)
    (hr : ∀ i ∈ (labelScan n s u).asks z, InRange i → FreeAt U H (drawSlot i)) :
    pos z ∈ U ∧ labelCore H s u z + unitSlot (pos z) + unitSlot (pos (reflect s u z)) ≤ bag U := by
  have hv (i : Fin 4) := hr _ (scan_mem (D:=labelBand s u) (labelAsk s u) z (mem_univ i))
  have h₁ : FreeAt U H (pos z) := hv 0 (fun h => False.elim (Bool.false_ne_true h))
  have h₂ : FreeAt U H (pos (reflect s u z)) := hv 1 (fun h => False.elim (Bool.false_ne_true h))
  have h₃ : FreeAt U H (diff (gap s z)) := hv 2 (fun _ => label_distance hu hz)
  have h₄ : FreeAt U H (diff (gap u z)) := hv 3 (fun _ => central_distance hu z)
  obtain ⟨hrf,hgt⟩ := label_reflection hn hu hz
  have hzw : z ≠ reflect s u z := by omega
  exact ⟨h₁.1,push_four hh h₃ h₄ h₁ h₂
    (fun e => label_distinct hne hgt (Slot.diff.inj e)) (by simp) (by simp)
    (by simp) (by simp) (fun e => hzw (Slot.pos.inj e))⟩

theorem PairTests.label_choices (ht : PairTests labelScan a n ω) (hn : 200 ≤ n)
    (hu : u ∈ centralSet n) (hne : s ≠ u)
    (hh : H ≤ bag (poolSlots ω A)) (hsz : amount H ≤ 64) :
    Many (a*n) (fun z => z ∈ labelBand s u ∧ pos z ∈ poolSlots ω A ∧
      labelCore H s u z + unitSlot (pos z) + unitSlot (pos (reflect s u z)) ≤
      bag (poolSlots ω A)) := by
  apply (ht s u (label_wide hn hu s) A H ∅ hh hsz (by simp)).mono
  rintro z ⟨hz,_,hr⟩
  exact ⟨hz,label_requests hn hu hne hz hh hr⟩

theorem Fans.label_half (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hs : PairSupply (poolSlots ω A) a)
    (ht : PairTests labelScan a n ω) (hu : u ∈ centralSet n) (hne : s ≠ u) :
    CanBuildHalf (poolSlots ω A) 0 labelTag otherLabel (pos s) (pos u) a 0 := by
  intro D hh hd
  rw [add_zero] at hh
  let H := D + unitSlot (pos s) + unitSlot (pos u)
  refine hf.half_count ha hA hs (fun _ => s) (fun _ => u) (reflect s u) (labelCore H s u) ?_
  apply (ht.label_choices hn hu hne hh (by simp [amount_add,amount_unit]; omega)).mono
  rintro z ⟨hz,hz',hj⟩
  refine ⟨hz',hj,?_,fun b h => label_patch b (label_reflection hn hu hz).1 h⟩
  simp [labelCore,H,amount_add,amount_unit]
  omega

end LargeTrees.Completion
