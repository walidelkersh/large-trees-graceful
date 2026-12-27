import LargeTrees.Place.Closure

/-!
# Growing a sealed set with labels in windows

`grow_one`: a sealed labelled set, one new vertex `w` with its label in a window `O`, and the closure, whose vertices take labels in windows of their own.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {X X₀ : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} {v w : Fin (m+1)}

/-- Few labels are forbidden for a vertex with at most two labelled neighbours. -/
theorem win_bad (ht : G.IsTree) (hf : Valid G X f) (hX : X.Nonempty) (hv : v ∉ X) (hp : (previous G X v).card ≤ 2) :
    (univ.filter fun x => ¬ Valid G (insert v X) (update f v x)).card ≤ 5*X.card := by
  let C := (previous G X v).image f
  have hC : C.card ≤ 2 := card_image_le.trans hp
  let M := lengths G X f
  have hM : M.card + 1 ≤ X.card := (Nat.succ_le_succ card_image_le).trans (internal_le ht hX)
  let Sg := (C ×ˢ C).image fun p => p.1.val + p.2.val
  have hS : Sg.card ≤ 4 := card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hC hC)
  let B₂ := (univ : Finset (Fin (m+1))).filter fun x => 2*x.val ∈ Sg
  have h2 : B₂.card ≤ 4 := (card_le_card_of_injOn (fun x : Fin (m+1) => 2*x.val) (fun x hx => (mem_filter.1 hx).2) fun a _ b _ h => Fin.ext (by dsimp only at h; omega)).trans hS
  let U := X.image f ∪ blocked C M
  have hU : U.card ≤ X.card + 4*M.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le ((blocked_count _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hC))))
  suffices key : (univ.filter fun x => ¬ Valid G (insert v X) (update f v x)) ⊆ U ∪ B₂ from (card_le_card key).trans ((card_union_le _ _).trans (by omega))
  intro x hx
  refine Classical.byContradiction fun hxB => (mem_filter.1 hx).2 ?_
  rw [mem_union, not_or] at hxB
  have hS' : 2*x.val ∉ Sg := fun hh => hxB.2 (mem_filter.2 ⟨mem_univ _, hh⟩)
  have hx2 : x ∈ candidates univ (range (m+1)) C := by
    refine mem_filter.2 ⟨mem_univ _, fun y _ => mem_range.2 (Nat.lt_succ_of_le (dist_le _ _)), fun y hy z hz hh => Classical.byContradiction fun hne => ?_⟩
    refine hS' (mem_image.2 ⟨(y, z), mem_product.2 ⟨hy, hz⟩, ?_⟩)
    have h3 : distLabel x y = distLabel x z := hh
    have h4 : y.val ≠ z.val := fun h => hne (Fin.ext h)
    unfold distLabel at h3
    show y.val + z.val = _
    omega
  exact (hf.step hv (fun hh => hxB.1 (mem_union_left _ hh)) hx2 fun i hi hh => hxB.1 (mem_union_right _ (mem_biUnion.2 ⟨_, mem_image_of_mem f hi, mem_biUnion.2 ⟨_, hh,
    mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩))).ok

/-- One more vertex with at most two labelled neighbours, label in a window. -/
theorem win_step (ht : G.IsTree) (hf : Valid G X f) (hX : X.Nonempty) (hv : v ∉ X) (hp : (previous G X v).card ≤ 2) {O : Finset (Fin (m+1))}
    (hO : 5*X.card + 1 ≤ O.card) : ∃ x ∈ O, Valid G (insert v X) (update f v x) := by
  obtain ⟨x, hx, hxB⟩ := not_subset.1 (show ¬ O ⊆ univ.filter fun x => ¬ Valid G (insert v X) (update f v x) from fun hh => by
    have h1 := (card_le_card hh).trans (win_bad ht hf hX hv hp)
    omega)
  exact ⟨x, hx, Classical.byContradiction fun h => hxB (mem_filter.2 ⟨mem_univ _, h⟩)⟩
/-- Few vertices, compared with the number `g` of generators. -/
theorem gen_card (ht : G.IsTree) {g : ℕ} (h : 2*X.card ≤ (internal G X).card + 2*g) : X.card ≤ 2*g := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · have := internal_le ht hX; omega

/-- Closing with windows. -/
theorem win_close (ht : G.IsTree) (h0 : Sealed G X₀) {g : ℕ} {Md : Fin (m+1) → Finset (Fin (m+1))} (hMd : ∀ v, 2 ≤ G.degree v → 10*g + 1 ≤ (Md v).card) :
    ∀ (n : ℕ) (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)), (m+1) - (X₀ ∪ Y).card = n → Y.Nonempty → Disjoint X₀ Y → Y.card ≤ (internal G Y).card + 1 →
      Valid G (X₀ ∪ Y) f → 2*(X₀ ∪ Y).card ≤ (internal G (X₀ ∪ Y)).card + 2*g →
      ∃ X f', X₀ ∪ Y ⊆ X ∧ Sealed G X ∧ Valid G X f' ∧ 2*X.card ≤ (internal G X).card + 2*g ∧ (∀ v ∈ X₀ ∪ Y, f' v = f v) ∧ ∀ v ∈ X, v ∉ X₀ ∪ Y → f' v ∈ Md v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y f hn hY hd hc hf he0
    by_cases hs : Sealed G (X₀ ∪ Y)
    · exact ⟨_, f, Subset.rfl, hs, hf, he0, fun _ _ => rfl, fun _ h1 h2 => absurd h1 h2⟩
    obtain ⟨y, hy, hy2⟩ : ∃ y, y ∉ X₀ ∪ Y ∧ 1 < (previous G (X₀ ∪ Y) y).card := by
      unfold Sealed at hs; push_neg at hs; exact hs
    have hyX : y ∉ X₀ := fun hh => hy (mem_union_left _ hh)
    have hyY : y ∉ Y := fun hh => hy (mem_union_right _ hh)
    have h1 : (previous G (X₀ ∪ Y) y).card ≤ (previous G X₀ y).card + (previous G Y y).card := by
      refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
      obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
      rcases mem_union.1 hi1 with hh | hh
      · exact mem_union_left _ (mem_inter.2 ⟨hh, hi2⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨hh, hi2⟩)
    have h2 := h0 y hyX
    have h3 := internal_le (X:=insert y Y) ht (insert_nonempty _ _)
    rw [internal_add hyY, card_insert_of_not_mem hyY] at h3
    have h4 : (X₀ ∪ Y).card + 1 ≤ m + 1 := by
      have := card_le_univ (insert y (X₀ ∪ Y))
      rwa [card_insert_of_not_mem hy, Fintype.card_fin] at this
    have h5 := gen_card ht he0
    obtain ⟨x, hxM, hx⟩ := win_step ht hf (hY.mono subset_union_right) hy (by omega) (O:=Md y) (by
      have := hMd y (le_trans hy2 (by rw [← card_neighborFinset_eq_degree]; exact card_le_card inter_subset_right))
      omega)
    have he : insert y (X₀ ∪ Y) = X₀ ∪ insert y Y := (union_insert _ _ _).symm
    have h6 : (X₀ ∪ insert y Y).card = (X₀ ∪ Y).card + 1 := by rw [← he, card_insert_of_not_mem hy]
    have h7 := internal_add (G:=G) hy
    rw [he] at hx h7
    obtain ⟨X, f', k1, k2, k3, k4, k5, k6⟩ := ih ((m+1) - (X₀ ∪ insert y Y).card) (by omega) (insert y Y) _ rfl (insert_nonempty _ _) (disjoint_insert_right.2 ⟨hyX, hd⟩)
      (by rw [internal_add hyY, card_insert_of_not_mem hyY]; omega) hx (by omega)
    have hsub : X₀ ∪ Y ⊆ X₀ ∪ insert y Y := union_subset_union_right (subset_insert _ _)
    refine ⟨X, f', hsub.trans k1, k2, k3, k4, fun v hv => by rw [k5 v (hsub hv), update_of_ne fun he : v = y => hy (he ▸ hv)], fun v hv hv' => ?_⟩
    by_cases h8 : v = y
    · subst h8
      rw [k5 v (mem_union_right _ (mem_insert_self _ _)), update_self]; exact hxM
    · refine k6 v hv fun h9 => ?_
      rcases mem_union.1 h9 with h9 | h9
      · exact hv' (mem_union_left _ h9)
      · exact hv' (mem_union_right _ ((mem_insert.1 h9).resolve_left h8))

/-- **One generator.** -/
theorem grow_one (ht : G.IsTree) (h0 : Sealed G X₀) (hX : X₀.Nonempty) (hf : Valid G X₀ f) {g : ℕ} (hg : 2*X₀.card ≤ (internal G X₀).card + 2*g) (hw : w ∉ X₀)
    {O : Finset (Fin (m+1))} (hO : 10*g + 1 ≤ O.card) {Md : Fin (m+1) → Finset (Fin (m+1))} (hMd : ∀ v, 2 ≤ G.degree v → 10*(g+1) + 1 ≤ (Md v).card) :
    ∃ X f', X₀ ⊆ X ∧ w ∈ X ∧ Sealed G X ∧ Valid G X f' ∧ 2*X.card ≤ (internal G X).card + 2*(g+1) ∧ (∀ v ∈ X₀, f' v = f v) ∧ f' w ∈ O ∧ ∀ v ∈ X, v ∉ X₀ → v ≠ w → f' v ∈ Md v := by
  have h5 := gen_card ht hg
  obtain ⟨x, hxO, hx⟩ := win_step ht hf hX hw ((h0 w hw).trans one_le_two) (O:=O) (by omega)
  have he : insert w X₀ = X₀ ∪ {w} := by rw [union_comm]; rfl
  have h6 := internal_add (G:=G) hw
  have h7 := card_insert_of_not_mem hw
  rw [he] at hx h6 h7
  obtain ⟨X, f', k1, k2, k3, k4, k5, k6⟩ := win_close ht h0 hMd _ {w} _ rfl (singleton_nonempty _) (disjoint_singleton_right.2 hw) (by rw [card_singleton]; omega) hx (by omega)
  have hin : w ∈ X₀ ∪ {w} := mem_union_right _ (mem_singleton_self _)
  refine ⟨X, f', subset_union_left.trans k1, k1 hin, k2, k3, k4, fun v hv => ?_, ?_, fun v hv hv' hvw => k6 v hv fun h8 => ?_⟩
  · rw [k5 v (mem_union_left _ hv), update_of_ne fun he : v = w => hw (he ▸ hv)]
  · rw [k5 w hin, update_self]; exact hxO
  · rcases mem_union.1 h8 with h8 | h8
    · exact hv' h8
    · exact hvw (mem_singleton.1 h8)

end LargeTrees.Place
