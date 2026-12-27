import LargeTrees.Completion.Tiling
/-! Actual path witnesses for integral tilings. The induction for locate follows
Dumas's Graceful/Tiling.lean, Tiled.locate, with an endpoint pair in place of a
parent. Covers7 additionally asserts injectivity and is equivalent to the bag
form for pairings disjoint from the interior labels. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {E P D : Finset (Fin n)} {A : Finset (Pair n)}

theorem Tiled.locate {B : Bag n} (ht : Tiled B) (hc : ∀ a, B (pair a) ≤ 1) :
    ∃ X : Pair n → Inside n, ∀ s, 0 < B s → ∃ a, 0 < B (pair a) ∧ 0 < pathBag a (X a) s := by
  induction ht with
  | empty => exact ⟨fun a _ => a.1,fun _ h => False.elim (lt_irrefl _ h)⟩
  | path p x =>
    refine ⟨fun _ => x, fun _ h => ⟨p,?_,h⟩⟩
    simp [pathBag, sum_apply, unitSlot]
  | @add H K _ _ ih ik =>
    simp only [Pi.add_apply] at hc
    obtain ⟨X,h⟩ := ih (fun i => by have := hc i; omega)
    obtain ⟨Y,k⟩ := ik (fun i => by have := hc i; omega)
    refine ⟨fun a => if 0 < H (pair a) then X a else Y a,?_⟩
    intro s hs
    rcases (add_pos_iff (a := H s)).1 hs with hs | hs
    · obtain ⟨a, ha, he⟩ := h s hs
      exact ⟨a, Nat.add_pos_left ha _, by beta_reduce; rwa [if_pos ha]⟩
    · obtain ⟨a, ha, he⟩ := k s hs
      have only : ¬ 0 < H (pair a) := by have := hc a; omega
      exact ⟨a, Nat.add_pos_right _ ha, by beta_reduce; rwa [if_neg only]⟩

theorem bij_of_cover {I J : Type} [DecidableEq J] (f : I → J) (s : Finset I) (t : Finset J)
    (hs : t ⊆ s.image f) (hc : s.card = t.card) : Set.BijOn f ↑s ↑t := by
  have he : t = s.image f := eq_of_subset_of_card_le hs (card_image_le.trans hc.le)
  have hi : Set.InjOn f ↑s := injOn_of_card_image_eq (by rw [← he, hc])
  rw [he, coe_image]
  exact hi.bijOn_image

theorem path_pos {p : Pair n} {x : Inside n} {z : Fin n} (h : 0 < pathBag p x (pos z)) : ∃ i, x i = z := by
  by_contra! h'
  simp [pathBag, unitSlot, sum_apply, h'] at h

theorem path_diff {p : Pair n} {x : Inside n} {d : Fin n} (h : 0 < pathBag p x (diff d)) : ∃ i, edge p x i = d := by
  by_contra! h'
  simp [pathBag, unitSlot, sum_apply, h'] at h

theorem IsPairing.mem (ha : IsPairing E A) {p : Pair n} (hp : p ∈ A) : p.1 ∈ E ∧ p.2 ∈ E := by
  rw [← ha.cover]
  exact ⟨mem_biUnion.mpr ⟨p,hp,mem_insert_self _ _⟩,
    mem_biUnion.mpr ⟨p,hp,mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem vertices_inside (p : Pair n) (x : Inside n) (i : Fin 6) : vertices p x i.castSucc.succ = x i := by
  fin_cases i <;> rfl

theorem vertices_injective {p : Pair n} {x : Inside n} (h : p.1 ≠ p.2) (hi : Injective x)
    (hl : ∀ i, p.1 ≠ x i) (hr : ∀ i, p.2 ≠ x i) : Injective (vertices p x) := by
  let S : Finset (Fin n) := {p.1,p.2}
  have hd : Disjoint S (univ.image x) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz'
    rcases mem_insert.mp hz with hh | hh
    · exact hl i hh.symm
    · exact hr i (mem_singleton.mp hh).symm
  have hs : S ∪ univ.image x ⊆ univ.image (vertices p x) := by
    intro z hz
    rcases mem_union.mp hz with hv|hv
    · rcases mem_insert.mp hv with rfl | hv
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨7,mem_univ _,(mem_singleton.mp hv).symm⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i.castSucc.succ,mem_univ _,vertices_inside p x i⟩
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi, card_univ, Fintype.card_fin,
    show S.card = 2 from card_pair h] at hu
  have hj : Set.InjOn (vertices p x) ↑(univ : Finset (Fin 8)) :=
    injOn_of_card_image_eq (f := vertices p x) (s := univ) (le_antisymm card_image_le (by rw [card_univ, Fintype.card_fin]; exact hu))
  exact fun _ _ he => hj (mem_univ _) (mem_univ _) he

theorem Tiled.covers7 (ht : Tiled (demand A P D)) (ha : IsPairing E A) (hd : Disjoint E P) : Covers7 A P D := by
  obtain ⟨X,h⟩ := ht.locate (by intro a; simp [demand]; split <;> omega)
  have hB := ht.balanced ha
  let f := fun z : Pair n × Fin 6 => X z.1 z.2
  let g := fun z : Pair n × Fin 7 => edge z.1 (X z.1) z.2
  have hf : Set.BijOn f (↑A ×ˢ Set.univ) ↑P := by
    rw [← coe_univ, ← coe_product]
    refine bij_of_cover _ _ _ ?_ (by simp [hB.positions, Nat.mul_comm])
    intro z hz
    obtain ⟨p,hp,hu⟩ := h (pos z) (by simp [demand,hz])
    have hm : p ∈ A := by by_contra hn; simp [demand,hn] at hp
    obtain ⟨i,hi⟩ := path_pos hu
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hm,mem_univ _⟩,hi⟩
  have hg : Set.BijOn g (↑A ×ˢ Set.univ) ↑D := by
    rw [← coe_univ, ← coe_product]
    refine bij_of_cover _ _ _ ?_ (by simp [hB.lengths, Nat.mul_comm])
    intro z hz
    obtain ⟨p,hp,hu⟩ := h (diff z) (by simp [demand,hz])
    have hm : p ∈ A := by by_contra hn; simp [demand,hn] at hp
    obtain ⟨i,hi⟩ := path_diff hu
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hm,mem_univ _⟩,hi⟩
  refine ⟨X,?_,hf,hg⟩
  intro p hp
  have hp' (i : Fin 6) : (p,i) ∈ (↑A ×ˢ (Set.univ : Set (Fin 6))) := ⟨hp,Set.mem_univ _⟩
  have hi : Injective (X p) :=
    fun i j hij => congrArg Prod.snd (hf.injOn (hp' i) (hp' j) hij)
  obtain ⟨hl,hr⟩ := ha.mem hp
  exact vertices_injective (ha.distinct p hp) hi
    (fun i he => disjoint_left.mp hd hl (he.symm ▸ show X p i ∈ P from hf.mapsTo (hp' i)))
    (fun i he => disjoint_left.mp hd hr (he.symm ▸ show X p i ∈ P from hf.mapsTo (hp' i)))

end LargeTrees.Completion
