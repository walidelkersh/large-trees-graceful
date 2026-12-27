import LargeTrees.Completion.TypePrices

/-! D.3 §§2,4,5. Test the fractional inputs after an arbitrary small
deletion. Leaving the terminal available gives a companion supply even
when the forbidden set contains that terminal. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Rounding RandomTree.Fractional

def After (U : Finset (Slot n)) (k : ℕ) (P : Finset (Slot n) → Prop) :=
  ∀ B : Finset (Slot n), B.card ≤ k → P (U \ B)

variable {U V : Finset (Slot n)} {m : Mode} {c K δ δ' C : ℝ} {k : ℕ}
  {P Q : Finset (Slot n) → Prop} {s : Slot n}

theorem After.mono (h : After U k P) (h' : ∀ V ⊆ U, P V → Q V) : After U k Q := fun B hB => h' _ sdiff_subset (h B hB)

theorem Start.mono (h : Start U δ C) (he : δ ≤ δ') : Start U δ' C := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,hw,fun i => (hl i).trans he⟩

theorem Start.row (h : Start U δ C) (he : δ < 1) (hs : s ∈ U) :
    ∃ z ∈ paths U, s ∈ face z := by
  obtain ⟨w,_,hl⟩ := h
  let i : ↥U := ⟨s,hs⟩
  by_contra! hb
  have hz : load (block U) w i = 0 := by
    apply sum_eq_zero
    intro z _
    have hn : i ∉ block U z := fun h' => hb _ z.property (mem_filter.mp h').2
    simp [inc,hn]
  have ha := hl i
  rw [hz,sub_zero,abs_one] at ha
  exact not_le_of_gt he ha

theorem After.through (h : After U k (fun V => Start V δ C)) (he : δ < 1)
    (hs : s ∈ U) : Supply U k (Companion s) := by
  intro B hb
  have hh : s ∈ U \ B.erase s := mem_sdiff.mpr ⟨hs,not_mem_erase _ _⟩
  obtain ⟨z,hz,hi⟩ := (h _ (card_erase_le.trans hb)).row he hh
  refine ⟨(face z).erase s,⟨?_,disjoint_left.mpr ?_⟩,companion_of_path ⟨z,hz⟩ hi⟩
  · exact (erase_subset _ _).trans ((mem_filter.mp hz).2.1.trans sdiff_subset)
  intro i hB hX
  have hm := (mem_filter.mp hz).2.1 (mem_erase.mp hX).2
  exact (mem_sdiff.mp hm).2 (mem_erase.mpr ⟨(mem_erase.mp hX).1,hB⟩)

theorem After.typed (h : After U k (fun V => DenseTypes V m c)) (hn : 0 < n) (hc : 0 < c)
    (t) (ht : active m t) : Supply U k (Typed t) := by
  intro B hb
  have ht' : 0 < (typeRows (U \ B) t).card := by
    have hc' := lt_of_lt_of_le (by positivity) (h B hb t ht)
    exact_mod_cast hc'
  obtain ⟨z,hz⟩ := card_pos.mp ht'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  have hf := (mem_filter.mp h₁).2.1
  refine ⟨face z,⟨hf.trans sdiff_subset,disjoint_left.mpr ?_⟩,h₂,tiled_path ⟨z,h₁⟩⟩
  exact fun _ hi hj => (mem_sdiff.mp (hf hj)).2 hi

theorem After.matching (h : After U k fun V => DenseTypes V m c ∧
      (∀ j, j < 3 → Control V j K) ∧ Start V δ C)
    (hs : Supported m (profile U)) (hu : U.card ≤ 3*n)
    (hn : 0 < n) (hc : 0 < c) (hp : Separated U) (hk : 0 ≤ K)
    (he : δ ≤ 1/repairCost c K) : UniformMatching U k C := by
  intro B _ hb _ hv
  obtain ⟨ht,hm,hw⟩ := h B hb
  exact ht.matching (hs.mono (profile_mono sdiff_subset)) ((card_le_card sdiff_subset).trans hu)
    hn hc (hp.mono sdiff_subset) hk hm hv (hw.mono he)

end LargeTrees.Completion
