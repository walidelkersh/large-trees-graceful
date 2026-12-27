import LargeTrees.ManyLeaves.Modular

/-!
# Class 2, large sites: attaching leaves

**`attach`**: a balanced family of labelled leaves at vertices of `C` gives a signed consistent labelling of `C ∪ W`.
The balanced families come from `child_bal` and `walk_bal` (`ManyLeaves/GeneralPosition.lean`).
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

theorem exists_leaves {J : Type*} [DecidableEq J] (I : Finset J) (site : J → V) (Lv : V → Finset V)
    (hdis : ∀ m m', m ≠ m' → Disjoint (Lv m) (Lv m')) (hc : ∀ m, (I.filter fun i => site i = m).card ≤ (Lv m).card) :
    ∃ e : J → V, Set.InjOn e I ∧ ∀ i ∈ I, e i ∈ Lv (site i) := by
  have h : ∀ m, ∃ e : J → V, Set.InjOn e (I.filter fun i => site i = m) ∧ ∀ i ∈ I.filter (fun i => site i = m), e i ∈ Lv m :=
    fun m => by
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hc m)
      let q := equivOfCardEq hTc.symm
      refine ⟨fun i => if h : i ∈ I.filter (fun i => site i = m) then q ⟨i, h⟩ else m, fun i hi i' hi' e => ?_, fun i hi => ?_⟩
      · simp only [dif_pos (mem_coe.1 hi), dif_pos (mem_coe.1 hi')] at e
        exact congrArg Subtype.val (q.injective (Subtype.ext e))
      · simp only [dif_pos hi]; exact hT (q _).2
  choose e e1 e2 using h
  have e3 : ∀ i ∈ I, e (site i) i ∈ Lv (site i) := fun i hi => e2 _ i (mem_filter.2 ⟨hi, rfl⟩)
  refine ⟨fun i => e (site i) i, fun i hi i' hi' h => ?_, e3⟩
  have hs : site i = site i' := by
    by_contra hne
    exact disjoint_left.1 (hdis _ _ hne) (e3 i hi) (by simp only at h; rw [h]; exact e3 i' hi')
  simp only [hs] at h
  exact e1 (site i') (mem_filter.2 ⟨hi, hs⟩) (mem_filter.2 ⟨hi', rfl⟩) h

theorem attach {J : Type*} [DecidableEq J] [Nonempty J] {C : Finset V} {z : V} {p : V → V} {g : V → ℤ} (hz : z ∈ C) (hgz : g z = 0)
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (I : Finset J) (site : J → V) (lab : J → ℤ) (Lv : V → Finset V)
    (hsite : ∀ i ∈ I, site i ∈ C) (hLv : ∀ m, ∀ x ∈ Lv m, x ∉ C ∧ p x = m)
    (hc : ∀ m, (I.filter fun i => site i = m).card ≤ (Lv m).card) (hne : ∀ v ∈ C, v ≠ z → g v ≠ 0) (hne' : ∀ i ∈ I, lab i ≠ 0)
    (hinj : ∀ v ∈ C, ∀ w ∈ C, |g v| = |g w| → v = w) (hinj' : ∀ i ∈ I, ∀ j ∈ I, |lab i| = |lab j| → i = j)
    (hsep : ∀ v ∈ C, ∀ i ∈ I, |g v| ≠ |lab i|)
    (hb : ∑ v ∈ C.erase z, ({|g v|} : Multiset ℤ) + ∑ i ∈ I, {|lab i|} =
      ∑ v ∈ C.erase z, {|g v - g (p v)|} + ∑ i ∈ I, {|lab i - g (site i)|}) :
    ∃ (e : J → V) (g' : V → ℤ), Set.InjOn e I ∧ (∀ i ∈ I, e i ∈ Lv (site i) ∧ g' (e i) = lab i) ∧ (∀ v ∈ C, g' v = g v) ∧
      SCons (C ∪ I.image e) z p g' := by
  obtain ⟨e, e1, e2⟩ := exists_leaves I site Lv (fun m m' h => disjoint_left.2 fun x hx hx' => h
    ((hLv m x hx).2.symm.trans (hLv m' x hx').2)) hc
  obtain ⟨l, hl⟩ := exists_factor I e lab e1
  have hnC : ∀ i ∈ I, e i ∉ C := fun i hi => (hLv _ _ (e2 i hi)).1
  have hp : ∀ i ∈ I, p (e i) = site i := fun i hi => (hLv _ _ (e2 i hi)).2
  obtain ⟨g', g1, g2⟩ : ∃ g' : V → ℤ, (∀ v ∈ C, g' v = g v) ∧ ∀ i ∈ I, g' (e i) = lab i :=
    ⟨fun v => if v ∈ C then g v else l v, fun v hv => if_pos hv, fun i hi => by simp only; rw [if_neg (hnC i hi), hl i hi]⟩
  have hW : ∀ v ∈ C ∪ I.image e, v ∈ C ∨ ∃ i ∈ I, e i = v := fun v hv =>
    (mem_union.1 hv).imp id fun h => by simpa using h
  refine ⟨e, g', e1, fun i hi => ⟨e2 i hi, g2 i hi⟩, g1, mem_union_left _ hz, by rw [g1 z hz, hgz], fun v hv hvz => ?_,
    fun v hv w hw h => ?_, ?_⟩
  · rcases hW v hv with h | ⟨i, hi, rfl⟩
    · rw [g1 v h]; exact hne v h hvz
    · rw [g2 i hi]; exact hne' i hi
  · rcases hW v hv with h1 | ⟨i, hi, rfl⟩ <;> rcases hW w hw with h2 | ⟨j, hj, rfl⟩
    · rw [g1 v h1, g1 w h2] at h; exact hinj v h1 w h2 h
    · rw [g1 v h1, g2 j hj] at h; exact absurd h (hsep v h1 j hj)
    · rw [g2 i hi, g1 w h2] at h; exact absurd h.symm (hsep w h2 i hi)
    · rw [g2 i hi, g2 j hj] at h; rw [hinj' i hi j hj h]
  · have hd : Disjoint (C.erase z) (I.image e) := disjoint_left.2 fun v hv hv' => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv'
      exact hnC i hi (mem_of_mem_erase hv)
    have he : (C ∪ I.image e).erase z = C.erase z ∪ I.image e := by
      rw [erase_union_distrib, erase_eq_of_not_mem (s := I.image e) fun h => by
        obtain ⟨i, hi, h⟩ := mem_image.1 h; exact hnC i hi (h ▸ hz)]
    rw [val_map_sum, val_map_sum, he, sum_union hd, sum_union hd, sum_image e1, sum_image e1]
    have s1 : ∑ v ∈ C.erase z, ({|g' v|} : Multiset ℤ) = ∑ v ∈ C.erase z, {|g v|} :=
      sum_congr rfl fun v hv => by rw [g1 v (mem_of_mem_erase hv)]
    have s2 : ∑ v ∈ C.erase z, ({|g' v - g' (p v)|} : Multiset ℤ) = ∑ v ∈ C.erase z, {|g v - g (p v)|} :=
      sum_congr rfl fun v hv => by
        rw [g1 v (mem_of_mem_erase hv), g1 _ (hin v (mem_of_mem_erase hv) (ne_of_mem_erase hv))]
    have s3 : ∑ i ∈ I, ({|g' (e i)|} : Multiset ℤ) = ∑ i ∈ I, {|lab i|} := sum_congr rfl fun i hi => by rw [g2 i hi]
    have s4 : ∑ i ∈ I, ({|g' (e i) - g' (p (e i))|} : Multiset ℤ) = ∑ i ∈ I, {|lab i - g (site i)|} :=
      sum_congr rfl fun i hi => by rw [g2 i hi, hp i hi, g1 _ (hsite i hi)]
    rw [s1, s2, s3, s4, hb]

/-- Index of the leaves: children of sites, sites below sites, steps of walks. -/
abbrev LIdx (V : Type*) := V ⊕ V ⊕ (Σ _ : V, ℕ)

end LargeTrees.ManyLeaves
