import LargeTrees.Place.Families

/-!
# Private neighbours of contacts

`X` sealed, `C` a set of vertices outside `X` with a neighbour in `X` and degree at least two. All but `3 |X|` of them
can be matched to distinct neighbours that have no neighbour in `X`.
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Place
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))}

theorem pair_inj {α : Type} {X : Finset α} {s : α → α} {Y : Finset α} (hY : ∀ y ∈ Y, y ∉ X ∧ s y ∈ X) :
    Set.InjOn (fun y => s(y, s y)) (Y : Set α) := by
  intro y hy y' hy' he
  rcases Sym2.eq_iff.1 he with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact ((hY y hy).1 (h ▸ (hY y' hy').2)).elim

theorem private_nbrs (ht : G.IsTree) {X C : Finset (Fin (m+1))} (hX : Sealed G X)
    (hC : ∀ v ∈ C, v ∉ X ∧ (∃ s ∈ X, G.Adj v s) ∧ 2 ≤ G.degree v) :
    ∃ D ⊆ C, ∃ μ : Fin (m+1) → Fin (m+1), C.card ≤ D.card + 3*X.card ∧ Set.InjOn μ (D : Set (Fin (m+1))) ∧
      ∀ v ∈ D, μ v ∉ X ∧ G.Adj v (μ v) ∧ ∀ s ∈ X, ¬ G.Adj (μ v) s := by
  have h1 (v) : ∃ u, v ∈ C → u ∉ X ∧ G.Adj v u := by
    by_cases hv : v ∈ C
    · obtain ⟨h1, _, h2⟩ := hC v hv
      by_contra h3
      push_neg at h3
      have h4 : G.neighborFinset v ⊆ previous G X v := fun u hu => by
        refine mem_inter.2 ⟨Classical.byContradiction fun h5 => ?_, hu⟩
        exact (h3 u).2 h5 ((mem_neighborFinset _ _ _).1 hu)
      have h5 := (card_le_card h4).trans (hX v h1)
      rw [card_neighborFinset_eq_degree] at h5
      omega
    · exact ⟨v, fun h => (hv h).elim⟩
  choose μ hμ using h1
  let N (v : Fin (m+1)) : Prop := v ∉ X ∧ ∃ s ∈ X, G.Adj v s
  have h2 (v) : ∃ s, N v → s ∈ X ∧ G.Adj v s := by
    by_cases hv : N v
    · obtain ⟨_, s, hs, ha⟩ := id hv; exact ⟨s, fun _ => ⟨hs, ha⟩⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose s hs using h2
  have hCN {v} (hv : v ∈ C) : N v := ⟨(hC v hv).1, (hC v hv).2.1⟩
  -- edges of a set `X ∪ W`
  have cnt (W : Finset (Fin (m+1))) (E : Finset (Sym2 (Fin (m+1)))) (hW : W.Nonempty)
      (hE : ∀ a ∈ E, ∃ u ∈ W, ∃ v ∈ W, a = s(u, v) ∧ G.Adj u v ∧ u ∉ X ∧ v ∉ X) {Y : Finset (Fin (m+1))} (hY : Y ⊆ W)
      (hYN : ∀ y ∈ Y, N y) : Y.card + E.card + 1 ≤ X.card + W.card := by
    have h3 : Y.image (fun y => s(y, s y)) ∪ E ⊆ internal G (X ∪ W) := by
      refine union_subset (fun a ha => ?_) fun a ha => ?_
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
        obtain ⟨h4, h5⟩ := hs y (hYN y hy)
        exact Fam.mem_internal.2 ⟨h5, mem_union_right _ (hY hy), mem_union_left _ h4⟩
      · obtain ⟨u, hu, v, hv, rfl, huv, _⟩ := hE a ha
        exact Fam.mem_internal.2 ⟨huv, mem_union_right _ hu, mem_union_right _ hv⟩
    have h4 : Disjoint (Y.image fun y => s(y, s y)) E := disjoint_left.2 fun a ha ha' => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      obtain ⟨u, _, v, _, h5, _, hu, hv⟩ := hE _ ha'
      have h6 := (hs y (hYN y hy)).1
      rcases Sym2.eq_iff.1 h5 with ⟨_, h⟩ | ⟨_, h⟩
      exacts [hv (h ▸ h6), hu (h ▸ h6)]
    have h5 := card_le_card h3
    rw [card_union_of_disjoint h4, card_image_of_injOn (pair_inj fun y hy => ⟨(hYN y hy).1, (hs y (hYN y hy)).1⟩)] at h5
    have h6 := internal_le (X:=X ∪ W) ht (hW.mono subset_union_right)
    have h7 := card_union_le X W
    omega
  let C₁ := C.filter fun v => N (μ v)
  let C₂ := C.filter fun v => ¬ N (μ v)
  have c1 : C₁.card ≤ 2*X.card := by
    rcases C₁.eq_empty_or_nonempty with h | h
    · rw [h]; exact Nat.zero_le _
    have h3 : C₁.card ≤ 2*(C₁.image fun v => s(v, μ v)).card := by
      refine card_le_mul_card_image _ _ fun a ha => ?_
      obtain ⟨v, _, rfl⟩ := mem_image.1 ha
      refine (card_le_card (t:={v, μ v}) fun x hx => ?_).trans card_le_two
      rcases Sym2.eq_iff.1 (mem_filter.1 hx).2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> simp [h4]
    have h4 := cnt (C₁ ∪ C₁.image μ) (C₁.image fun v => s(v, μ v)) (h.mono subset_union_left) (fun a ha => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have h5 := hμ v (mem_filter.1 hv).1
      exact ⟨v, mem_union_left _ hv, μ v, mem_union_right _ (mem_image_of_mem _ hv), rfl, h5.2,
        (hC v (mem_filter.1 hv).1).1, h5.1⟩) Subset.rfl fun y hy => by
        rcases mem_union.1 hy with h5 | h5
        · exact hCN (mem_filter.1 h5).1
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 h5
          exact (mem_filter.1 hv).2
    omega
  have c2 : C₂.card ≤ X.card + (C₂.image μ).card := by
    rcases C₂.eq_empty_or_nonempty with h | h
    · rw [h]; exact Nat.zero_le _
    have h3 : (C₂.image fun v => s(v, μ v)).card = C₂.card := by
      refine card_image_of_injOn fun v hv v' hv' he => ?_
      rcases Sym2.eq_iff.1 he with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact ((mem_filter.1 hv').2 (h ▸ hCN (mem_filter.1 hv).1)).elim
    have h4 := cnt (C₂ ∪ C₂.image μ) (C₂.image fun v => s(v, μ v)) (h.mono subset_union_left) (fun a ha => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have h5 := hμ v (mem_filter.1 hv).1
      exact ⟨v, mem_union_left _ hv, μ v, mem_union_right _ (mem_image_of_mem _ hv), rfl, h5.2,
        (hC v (mem_filter.1 hv).1).1, h5.1⟩) (Y:=C₂) subset_union_left fun y hy => hCN (mem_filter.1 hy).1
    have h5 := card_union_le C₂ (C₂.image μ)
    omega
  -- one contact for each private neighbour
  have h3 (u) : ∃ v, u ∈ C₂.image μ → v ∈ C₂ ∧ μ v = u := by
    by_cases hu : u ∈ C₂.image μ
    · obtain ⟨v, hv, h⟩ := mem_image.1 hu; exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨u, fun h => (hu h).elim⟩
  choose g hg using h3
  refine ⟨(C₂.image μ).image g, fun v hv => ?_, μ, ?_, fun v hv v' hv' he => ?_, fun v hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 (hg u hu).1).1
  · rw [card_image_of_injOn fun u hu u' hu' he => by
      rw [← (hg u hu).2, ← (hg u' hu').2]; exact congrArg μ he]
    have h4 : C₁.card + C₂.card = C.card := filter_card_add_filter_neg_card_eq_card _
    omega
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hv)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 (mem_coe.1 hv')
    rw [(hg u hu).2, (hg u' hu').2] at he
    rw [he]
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    obtain ⟨h4, h5⟩ := mem_filter.1 (hg u hu).1
    have h6 := hμ _ h4
    exact ⟨h6.1, h6.2, fun s hs ha => h5 ⟨h6.1, s, hs, ha⟩⟩

end LargeTrees.Struct
