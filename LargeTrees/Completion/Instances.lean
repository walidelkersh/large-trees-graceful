import LargeTrees.Completion.Edits

/-! D.3 §4. Deleting slots preserves the surviving pairs, their
orientation and their disjointness. The deleted endpoints cost
at most two edits for each deleted slot. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def Instance (ω : Colouring n) (ρ : ℝ) (U : Finset (Slot n)) :=
  ∃ E P D A, Permitted ω ρ E P D ∧ IsPairing E A ∧ U = resources A P D

abbrev Goal := ∀ n : ℕ, Finset (Slot n) → Prop
def OnPools (F : Goal) : Event := fun n ω =>
  ∀ A, IsPairing (initE ω) A → F n (resources A (initP ω) (initD ω))

def OnInstances (ρ : ℝ) (F : Goal) : Event := fun n ω =>
  ∀ U, Instance ω ρ U → F n U

variable {S T E P D : Finset (Fin n)} {A A' : Finset (Pair n)}
  {U V : Finset (Slot n)} {q ρ η : ℝ} {ω : Colouring n} {F : Goal}

theorem Secure.instances (h : Secure q (OnPools F)) :
    ∃ ρ : ℝ, 0 < ρ ∧ HighProb q (OnInstances ρ F) := by
  obtain ⟨ρ,hρ,hh⟩ := h.permitted
  refine ⟨ρ,hρ,hh.mono ?_⟩
  filter_upwards with n
  rintro ω hw _ ⟨E,P,D,A,he,ha,rfl⟩
  obtain ⟨σ,rfl,rfl,rfl,hσ⟩ := hw E P D he
  exact hσ _ ha

theorem Instance.mono (h : Instance ω ρ U) (he : ρ ≤ η) : Instance ω η U := by
  obtain ⟨E,P,D,A,h,ha,rfl⟩ := h
  have hh := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)
  exact ⟨E,P,D,A,⟨h.endpoint,h.lengths,h.apart,h.editE.trans hh,h.editP.trans hh,
    h.editD.trans hh⟩,ha,rfl⟩

theorem IsPairing.restrict (h : IsPairing E A) (ha : A' ⊆ A) :
    ∃ E' ⊆ E, IsPairing E' A' := by
  refine ⟨A'.biUnion (fun p => {p.1,p.2}),?_,fun p hp => h.distinct p (ha hp),?_,rfl⟩
  · rw [← h.cover]
    exact biUnion_subset_biUnion_of_subset_left _ ha
  exact fun _ hp _ hr => h.apart (ha hp) (ha hr)

theorem subresources (h : V ⊆ resources A P D) :
    ∃ A' ⊆ A, ∃ P' ⊆ P, ∃ D' ⊆ D, V = resources A' P' D' := by
  refine ⟨A.filter (fun p => pair p ∈ V),filter_subset _ _,
    P.filter (fun i => pos i ∈ V),filter_subset _ _,
    D.filter (fun d => diff d ∈ V),filter_subset _ _,?_⟩
  ext s
  constructor
  · intro hs
    have hr := h hs
    cases s <;> simp [resources,hs] at hr ⊢ <;> assumption
  cases s <;> simp [resources]

theorem edit_triangle (S T V : Finset (Fin n)) :
    editCost S V ≤ editCost S T + editCost T V := by
  have h : altered S V ⊆ altered S T ∪ altered T V := by
    intro i
    simp only [altered,mem_union,mem_sdiff]
    by_cases hi : i ∈ T <;> tauto
  exact (card_le_card h).trans (card_union_le _ _)

theorem edit_reduce (hv : T ⊆ S) (h : (editCost E S:ℝ) ≤ ρ*n)
    (hk : S.card ≤ T.card + 2*V.card) (hc : ρ*n + 2*V.card ≤ η*n) :
    (editCost E T:ℝ) ≤ η*n := by
  have hh : editCost S T + T.card = S.card := by
    rw [editCost,sdiff_eq_empty_iff_subset.mpr hv,union_empty]
    exact card_sdiff_add_card_eq_card hv
  have hh' : editCost S T ≤ 2*V.card := by omega
  have hx : (editCost S T:ℝ) ≤ 2*V.card := by exact_mod_cast hh'
  apply (Nat.cast_le.mpr (edit_triangle E S T)).trans
  rw [Nat.cast_add]
  exact (add_le_add h hx).trans hc

theorem Instance.delete (h : Instance ω ρ U) (hc : ρ*n + 2*V.card ≤ η*n) :
    Instance ω η (U \ V) := by
  obtain ⟨E,P,D,A,h,ha,rfl⟩ := h
  obtain ⟨A',ha',P',hp,D',hd,he⟩ :=
    subresources (show resources A P D \ V ⊆ resources A P D from sdiff_subset)
  obtain ⟨E',he',ha''⟩ := ha.restrict ha'
  have hb : (resources A P D).card ≤ (resources A P D \ V).card + V.card :=
    card_le_card_sdiff_add_card
  rw [he,card_resources,card_resources] at hb
  have hA := card_le_card ha'
  have hP := card_le_card hp
  have hD := card_le_card hd
  refine ⟨E',P',D',A',⟨he'.trans h.endpoint,hd.trans h.lengths,
    h.apart.mono he' hp,?_,?_,?_⟩,ha'',he⟩
  · apply edit_reduce he' h.editE _ hc
    rw [ha.card,ha''.card]
    omega
  · exact edit_reduce hp h.editP (by omega) hc
  exact edit_reduce hd h.editD (by omega) hc

theorem Instance.after (h : Instance ω ρ U) (hc : ρ*n + 2*V.card ≤ η*n)
    (ha : OnInstances η F n ω) : F n (U \ V) := ha _ (h.delete hc)

end LargeTrees.Completion
