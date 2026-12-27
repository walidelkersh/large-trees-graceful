import LargeTrees.Place.Finish

/-!
# A sealed separator with small labels (`parents.tex`, "Separator")

`Sealed G X`: every vertex outside `X` has at most one neighbour in `X`. `exists_sealed`: given
vertices `w 0, w 1, …, w (k-1)` there is a sealed set `X` of at most `2k` vertices containing them, with a
valid labelling by multiples of `a`, in which `w j` has label at most `18 a (j+1)` and `w 0` has label zero.
A new vertex of the closure has one neighbour in the old sealed set and one in the connected addition.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m a g : ℕ} {G : SimpleGraph (Fin (m+1))} {X X₀ Y : Finset (Fin (m+1))}
  {f : Fin (m+1) → Fin (m+1)} {v : Fin (m+1)}

def Sealed (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1))) : Prop :=
  ∀ v, v ∉ X → (previous G X v).card ≤ 1

theorem internal_le (ht : G.IsTree) (hX : X.Nonempty) : (internal G X).card + 1 ≤ X.card := by
  obtain ⟨z, hz⟩ := hX
  obtain ⟨R⟩ := rooted ht z
  have h1 := R.bound hz
  have h2 := card_pos.2 ⟨z, hz⟩
  omega

theorem internal_add (hv : v ∉ X) :
    (internal G (insert v X)).card = (internal G X).card + (previous G X v).card := by
  have h1 : internal G (insert v X) = internal G X ∪ (previous G X v).image fun i => s(v, i) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [internal, previous, mem_union, mem_inter, mk_mem_sym2_iff, mem_insert, mem_image,
        mem_neighborFinset, mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro ⟨h, hi, hj⟩
        rcases hi with rfl | hi
        · rcases hj with rfl | hj
          · exact absurd h (G.loopless _)
          · exact Or.inr ⟨j, ⟨hj, h⟩, rfl⟩
        · rcases hj with rfl | hj
          · exact Or.inr ⟨i, ⟨hi, h.symm⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨h, hi, hj⟩
      · rintro (⟨h, hi, hj⟩ | ⟨x, ⟨hx, h⟩, he⟩)
        · exact ⟨h, Or.inr hi, Or.inr hj⟩
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h, Or.inl rfl, Or.inr hx⟩
          · exact ⟨h.symm, Or.inr hx, Or.inl rfl⟩
  have h2 : Disjoint (internal G X) ((previous G X v).image fun i => s(v, i)) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨i, _, rfl⟩ := mem_image.1 he'
    exact hv (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1
  rw [h1, card_union_of_disjoint h2, card_image_of_injective _ fun i j h => by
    rcases Sym2.eq_iff.1 h with h | h
    · exact h.2
    · exact h.2.trans h.1]

/-- Small spaced labels on `X`; `g` counts the generators. -/
structure Grown (G : SimpleGraph (Fin (m+1))) (a g : ℕ) (X : Finset (Fin (m+1)))
    (f : Fin (m+1) → Fin (m+1)) : Prop where
  valid : Valid G X f
  mult : ∀ v ∈ X, a ∣ (f v).val
  small : ∀ v ∈ X, (f v).val ≤ 9*a*X.card
  edges : 2*X.card ≤ (internal G X).card + 2*g

theorem Grown.card_le (ht : G.IsTree) (h : Grown G a g X f) : X.card ≤ 2*g := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · have := internal_le ht hX
    have := h.edges
    omega

theorem Grown.mono {g' : ℕ} (h : Grown G a g X f) (hg : g ≤ g') : Grown G a g' X f :=
  ⟨h.valid, h.mult, h.small, h.edges.trans (by omega)⟩

/-- One more vertex with at most two labelled neighbours. -/
theorem Grown.add (ht : G.IsTree) (h : Grown G a g X f) (ha : 1 ≤ a) (hX : X.Nonempty) (hv : v ∉ X)
    (hp : (previous G X v).card ≤ 2) {g' : ℕ} (hg : 2*(g+1) ≤ (previous G X v).card + 2*g')
    (hm : 9*a*(X.card+1) ≤ m) : ∃ x, Grown G a g' (insert v X) (update f v x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = X.card := ⟨_, rfl⟩
  let T := range (9*n+10)
  have hT (t) (ht : t ∈ T) : a*t ≤ 9*a*(n+1) := by
    have h1 : t ≤ 9*(n+1) := by have := mem_range.1 ht; omega
    exact (Nat.mul_le_mul_left a h1).trans (le_of_eq (by ring))
  rw [← hn] at hm
  let c : ℕ → Fin (m+1) := fun t => ⟨a*t % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hc (t) (ht : t ∈ T) : (c t).val = a*t :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((hT t ht).trans hm))
  have hci : Set.InjOn c ↑T := fun s hs t ht hh => by
    have h1 : a*s = a*t := by rw [← hc s hs, ← hc t ht, hh]
    exact Nat.eq_of_mul_eq_mul_left ha h1
  let C := (previous G X v).image f
  have hC : C.card ≤ 2 := card_image_le.trans hp
  let M := lengths G X f
  have hM : M.card + 1 ≤ n := by
    rw [hn]; exact (Nat.succ_le_succ card_image_le).trans (internal_le ht hX)
  let U := X.image f ∪ blocked C M
  have hU : U.card ≤ n + 4*M.card := (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans hn.ge) ((blocked_count _ _).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hC))))
  let Sg := (C ×ˢ C).image fun p => p.1.val + p.2.val
  have hS : Sg.card ≤ 4 := card_image_le.trans (by
    rw [card_product]; exact Nat.mul_le_mul hC hC)
  let B₁ := T.filter fun t => c t ∈ U
  let B₂ := T.filter fun t => 2*(a*t) ∈ Sg
  have h1 : B₁.card ≤ U.card := card_le_card_of_injOn c (fun t ht => (mem_filter.1 ht).2)
    fun s hs t ht hh => hci (mem_filter.1 hs).1 (mem_filter.1 ht).1 hh
  have h2 : B₂.card ≤ 4 := (card_le_card_of_injOn (fun t => 2*(a*t)) (fun t ht => (mem_filter.1 ht).2)
    fun s _ t _ hh => by
      have h3 : 2*(a*s) = 2*(a*t) := hh
      exact Nat.eq_of_mul_eq_mul_left ha (by omega)).trans hS
  obtain ⟨t, htT, htB⟩ := not_subset.1 (show ¬ T ⊆ B₁ ∪ B₂ from fun hh => by
    have h3 := (card_le_card hh).trans (card_union_le _ _)
    rw [card_range] at h3
    omega)
  rw [mem_union, not_or] at htB
  have hU' : c t ∉ U := fun hh => htB.1 (mem_filter.2 ⟨htT, hh⟩)
  have hS' : 2*(a*t) ∉ Sg := fun hh => htB.2 (mem_filter.2 ⟨htT, hh⟩)
  have hx1 : c t ∉ X.image f := fun hh => hU' (mem_union_left _ hh)
  have hx2 : c t ∈ candidates univ (range (m+1)) C := by
    refine mem_filter.2 ⟨mem_univ _, fun y _ => mem_range.2 (Nat.lt_succ_of_le (dist_le _ _)), ?_⟩
    intro y hy z hz hh
    by_contra hne
    refine hS' (mem_image.2 ⟨(y, z), mem_product.2 ⟨hy, hz⟩, ?_⟩)
    have h3 : distLabel (c t) y = distLabel (c t) z := hh
    have h4 : y.val ≠ z.val := fun h => hne (Fin.ext h)
    have h5 := hc t htT
    unfold distLabel at h3
    show y.val + z.val = _
    omega
  have hx3 : ∀ i ∈ previous G X v, distLabel (c t) (f i) ∉ lengths G X f := fun i hi hh =>
    hU' (mem_union_right _ (mem_biUnion.2 ⟨_, mem_image_of_mem f hi, mem_biUnion.2 ⟨_, hh,
      mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩))
  have h3 := h.valid.step hv hx1 hx2 hx3
  have hold (u) (hu : u ∈ X) : update f v (c t) u = f u :=
    update_of_ne (fun he : u = v => hv (he ▸ hu)) _ _
  refine ⟨c t, h3.ok, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rcases mem_insert.1 hu with rfl | hu
    · rw [update_self, hc t htT]; exact dvd_mul_right _ _
    · rw [hold u hu]; exact h.mult u hu
  · rw [card_insert_of_not_mem hv, ← hn]
    rcases mem_insert.1 hu with rfl | hu
    · rw [update_self, hc t htT]; exact hT t htT
    · rw [hold u hu]
      exact (h.small u hu).trans (Nat.mul_le_mul_left _ (by omega))
  · have h4 := h.edges
    rw [card_insert_of_not_mem hv, internal_add hv]
    omega

/-- Closing a sealed set after a connected addition. -/
theorem Grown.close (ht : G.IsTree) (ha : 1 ≤ a) (hm : 9*a*(2*g+1) ≤ m) (h0 : Sealed G X₀) :
    ∀ (n : ℕ) (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)), (m+1) - (X₀ ∪ Y).card = n →
      Y.Nonempty → Disjoint X₀ Y → Y.card ≤ (internal G Y).card + 1 → Grown G a g (X₀ ∪ Y) f →
      ∃ X f', X₀ ∪ Y ⊆ X ∧ Sealed G X ∧ Grown G a g X f' ∧ ∀ v ∈ X₀ ∪ Y, f' v = f v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y f hn hY hd hc h
    by_cases hs : Sealed G (X₀ ∪ Y)
    · exact ⟨_, f, Subset.rfl, hs, h, fun _ _ => rfl⟩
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
    have h5 := h.card_le ht
    obtain ⟨x, hx⟩ := h.add ht ha (hY.mono subset_union_right) hy (by omega) (g':=g) (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans hm)
    have he : insert y (X₀ ∪ Y) = X₀ ∪ insert y Y := (union_insert _ _ _).symm
    have h6 : (X₀ ∪ insert y Y).card = (X₀ ∪ Y).card + 1 := by
      rw [← he, card_insert_of_not_mem hy]
    rw [he] at hx
    obtain ⟨X, f', k1, k2, k3, k4⟩ := ih ((m+1) - (X₀ ∪ insert y Y).card) (by omega) (insert y Y) _ rfl
      (insert_nonempty _ _) (disjoint_insert_right.2 ⟨hyX, hd⟩) (by
        rw [internal_add hyY, card_insert_of_not_mem hyY]; omega) hx
    have hsub : X₀ ∪ Y ⊆ X₀ ∪ insert y Y := union_subset_union_right (subset_insert _ _)
    exact ⟨X, f', hsub.trans k1, k2, k3, fun v hv => by
      rw [k4 v (hsub hv), update_of_ne fun he : v = y => hy (he ▸ hv)]⟩

theorem grow (ht : G.IsTree) (ha : 1 ≤ a) (w : ℕ → Fin (m+1)) (k : ℕ) (hm : 9*a*(2*(k+1)+1) ≤ m) :
    ∃ X f, Sealed G X ∧ Grown G a (k+1) X f ∧ (f (w 0)).val = 0 ∧
      ∀ j ≤ k, w j ∈ X ∧ (f (w j)).val ≤ 18*a*(j+1) := by
  induction k with
  | zero =>
    refine ⟨{w 0}, fun _ => 0, fun v _ => (card_le_card inter_subset_left).trans (card_singleton _).le,
      ⟨⟨?_, ?_⟩, fun _ _ => dvd_zero _, fun _ _ => Nat.zero_le _, ?_⟩, rfl, fun j hj => ?_⟩
    · rw [coe_singleton]; exact Set.injOn_singleton _ _
    · have h1 := internal_le (X:={w 0}) ht (singleton_nonempty _)
      rw [card_singleton] at h1
      have h2 : internal G {w 0} = ∅ := card_eq_zero.1 (by omega)
      rw [h2, coe_empty]; exact Set.injOn_empty _
    · rw [card_singleton]; omega
    · obtain rfl : j = 0 := by omega
      exact ⟨mem_singleton_self _, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨X, f, h1, h2, h3, h4⟩ := ih ((Nat.mul_le_mul_left _ (by omega)).trans hm)
    have h5 := h2.card_le ht
    by_cases hw : w (k+1) ∈ X
    · refine ⟨X, f, h1, h2.mono (Nat.le_succ _), h3, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (k+1) with hj' | hj'
      · exact h4 j (by omega)
      · obtain rfl : j = k+1 := by omega
        refine ⟨hw, (h2.small _ hw).trans ?_⟩
        calc 9*a*X.card ≤ 9*a*(2*(k+1+1)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
    have hX : X.Nonempty := ⟨_, (h4 0 (Nat.zero_le _)).1⟩
    have h6 := h1 _ hw
    obtain ⟨x, hx⟩ := h2.add ht ha hX hw (by omega) (g':=k+1+1) (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans hm)
    have he : insert (w (k+1)) X = X ∪ {w (k+1)} := by rw [union_comm]; rfl
    have h7 := hx.small _ (mem_insert_self _ _)
    rw [card_insert_of_not_mem hw] at h7
    rw [he] at hx
    obtain ⟨X', f', k1, k2, k3, k4⟩ := Grown.close ht ha hm h1 _ {w (k+1)} _ rfl
      (singleton_nonempty _) (disjoint_singleton_right.2 hw) (by rw [card_singleton]; omega) hx
    have hold (j) (hj : j ≤ k) : f' (w j) = f (w j) := by
      have hj' := (h4 j hj).1
      rw [k4 _ (mem_union_left _ hj'), update_of_ne fun he : w j = w (k+1) => hw (he ▸ hj')]
    refine ⟨X', f', k2, k3, by rw [hold 0 (Nat.zero_le _), h3], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (k+1) with hj' | hj'
    · rw [hold j (by omega)]
      exact ⟨k1 (mem_union_left _ (h4 j (by omega)).1), (h4 j (by omega)).2⟩
    · obtain rfl : j = k+1 := by omega
      have hin : w (k+1) ∈ X ∪ {w (k+1)} := mem_union_right _ (mem_singleton_self _)
      refine ⟨k1 hin, ?_⟩
      rw [k4 _ hin]
      refine h7.trans ?_
      calc 9*a*(X.card+1) ≤ 9*a*(2*(k+1+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

/-- **The separator**: sealed, small, spaced labels, and `w j` labelled early. -/
theorem exists_sealed (ht : G.IsTree) (ha : 1 ≤ a) (w : ℕ → Fin (m+1)) {k : ℕ} (hk : 1 ≤ k)
    (hm : 9*a*(2*k+1) ≤ m) : ∃ X f, Sealed G X ∧ Valid G X f ∧ X.card ≤ 2*k ∧ (f (w 0)).val = 0 ∧
      (∀ v ∈ X, a ∣ (f v).val ∧ (f v).val ≤ 18*a*k) ∧
      ∀ j < k, w j ∈ X ∧ (f (w j)).val ≤ 18*a*(j+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨X, f, h1, h2, h3, h4⟩ := grow ht ha w k hm
  have h5 := h2.card_le ht
  refine ⟨X, f, h1, h2.valid, h5, h3, fun v hv => ⟨h2.mult v hv, (h2.small v hv).trans ?_⟩,
    fun j hj => h4 j (by omega)⟩
  calc 9*a*X.card ≤ 9*a*(2*(k+1)) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

end LargeTrees.Place
