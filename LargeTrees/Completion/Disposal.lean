import LargeTrees.Completion.Instances
import LargeTrees.Completion.Lists

/-! D.3 §4. Greedy removal of a rare pair parity before the
fractional adjustment. We use positive through-load only and allow
the deleted slots to be chosen adaptively. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def LargePairs (U : Finset (Slot n)) (m : Mode) (κ : ℝ) :=
  (live m .ep → κ*n ≤ profile U .ep) ∧ (live m .op → κ*n ≤ profile U .op)

def LocalData (κ c C : ℝ) : Goal := fun _ U =>
  Start U (tolerance c) C ∧ ∀ m, LargePairs U m κ → Lists U m c

def Enough (q : ℝ) : Goal := fun n U => 3*q*n/4 ≤ rows (profile U)

variable {U V R : Finset (Slot n)} {q ρ η c C δ κ β : ℝ} {m : Mode} {k : ℕ}
  {ω : Colouring n}

theorem cover_small (hr : R ⊆ U) (h : ∀ V ⊆ U, V.card ≤ 14*R.card →
      ∀ s ∈ U \ V, ∃ z ∈ paths (U \ V), s ∈ face z) :
    ∃ V ⊆ U, R ⊆ V ∧ Tiled (bag V) ∧ V.card ≤ 14*R.card := by
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨∅,empty_subset _,empty_subset _,by simpa [bag] using (Tiled.empty (n:=n)),by simp⟩
  | @insert s R hnot ih =>
    obtain ⟨hs,hr⟩ := insert_subset_iff.mp hr
    rw [card_insert_of_not_mem hnot] at h ⊢
    obtain ⟨V,hv,hR,ht,hc⟩ := ih hr (fun W hw hb => h _ hw (by omega))
    by_cases hm : s ∈ V
    · exact ⟨V,hv,insert_subset_iff.mpr ⟨hm,hR⟩,ht,by omega⟩
    obtain ⟨z,hz,he⟩ := h V hv (by omega) s (mem_sdiff.mpr ⟨hs,hm⟩)
    have hf := (mem_filter.mp hz).2.1
    refine ⟨V ∪ face z,union_subset hv (hf.trans sdiff_subset),
      insert_subset_iff.mpr ⟨mem_union_right _ he,hR.trans subset_union_left⟩,?_,?_⟩
    · rw [bag_of_disjoint (subset_sdiff.mp hf).2.symm]
      exact ht.add (tiled_path ⟨z,hz⟩)
    have hsize : (face z).card = 14 := path_size ⟨z,hz⟩
    exact (card_union_le _ _).trans (by omega)

theorem Instance.dispose (hi : Instance ω ρ U) (hw : OnInstances η (LocalData κ c C) n ω)
    (hr : R ⊆ U) (hb : ρ*n + 28*R.card ≤ η*n) :
    ∃ V ⊆ U, R ⊆ V ∧ Tiled (bag V) ∧ V.card ≤ 14*R.card := by
  apply cover_small hr
  intro V _ hv s hs
  have hv' : (V.card:ℝ) ≤ 14*R.card := by exact_mod_cast hv
  have hh := hi.after (V:=V) (by linarith only [hv',hb]) hw
  exact hh.1.row (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) hs

theorem profile_loss (j : Part) : (profile U j:ℝ) ≤ profile (U \ V) j + (V.card:ℝ) := by
  have hs : group U j \ V ⊆ group (U \ V) j := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,hb⟩,he⟩
  have hc : profile U j ≤ profile (U \ V) j + V.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hs) _)
  exact_mod_cast hc

theorem LargePairs.delete (h : LargePairs U m κ) (hb : η*n + V.card ≤ κ*n) : LargePairs (U \ V) m η := by
  constructor
  · intro hl
    linarith only [h.1 hl,hb,profile_loss (U:=U) (V:=V) .ep]
  intro hl
  linarith only [h.2 hl,hb,profile_loss (U:=U) (V:=V) .op]

theorem profile_removed {j : Part} (h : group U j ⊆ V) : profile (U \ V) j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  intro i hi
  obtain ⟨hm,hj⟩ := mem_filter.mp hi
  exact (mem_sdiff.mp hm).2 (h (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,hj⟩))

theorem core_after_disposal (hs : Supported m (profile (U \ V))) (ht : V ⊆ U)
    (hv : Tiled (bag V)) (hi : Instance ω ρ U)
    (hw : OnInstances η (LocalData κ c C) n ω) (hn : 0 < n) (hc : 0 < c)
    (hβ : 0 < β) (hp : LargePairs (U \ V) m (κ+β))
    (hb : ρ*n + 2*V.card + 2*(β*n) ≤ η*n) : Core U β C := by
  have hu : U.card ≤ 3*n ∧ Separated U := by
    obtain ⟨_,_,_,_,_,ha,rfl⟩ := hi
    exact ⟨size_resources ha Subset.rfl,ha.separated⟩
  apply core_of_lists ht hv hs hu.1 hu.2 hn hc
  intro W hW
  have hw' := (Nat.cast_le.mpr hW).trans (cut_le β hβ.le n)
  have hi' := hi.delete (V:=V) (η:=η-2*β) (by linarith only [hb])
  have hl := hi'.after (V:=W) (by linarith only [hw']) hw
  exact ⟨hl.2 m (hp.delete (by linarith only [hw'])),hl.1⟩

end LargeTrees.Completion
