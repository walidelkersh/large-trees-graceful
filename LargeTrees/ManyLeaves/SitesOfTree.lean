import LargeTrees.ManyLeaves.OnePile
import LargeTrees.ManyLeaves.OrientAnchors
import LargeTrees.ManyLeaves.TreeCount

/-!
# Class 2, large sites: the data of an actual tree

**`exists_tree_data`**: anchors, ports, core, sites and bare sections of a tree with many large sites, with explicit losses.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

set_option maxHeartbeats 1000000 in
theorem exists_tree_data (hn : 2 ≤ n) (ht : G.IsTree) {Lg : Finset (Fin n)} {b a₀ : Fin n} (hb : b ∈ Lg) (ha : a₀ ∈ Lg) (hab : a₀ ≠ b)
    {B y₁ : ℕ} (hy₁ : 64 ≤ y₁) (hLg : Lg.card ≤ 4 * y₁ ^ 2) (hpile : ∀ m ∈ Lg, y₁ ^ 58 ≤ pile G m) (hB : ∀ m, m ≠ b → pile G m ≤ B)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : Graceful G ∨ ∃ (u v : Fin n) (T : Prune.Rooted G v) (C X₀ X : Finset (Fin n)) (N : ℕ) (y : ℕ → ℕ → Fin n),
      (u ≠ v ∧ u ∈ C ∧ v ∈ C ∧ (∀ x, T.p x ∈ C) ∧ T.p u ∈ X₀ ∧ T.p (T.p u) ∈ X₀) ∧
      (T.p u = v ∨ T.p (T.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X₀ ∧ x ≠ u ∧ T.p x = T.p u) ∨
        ((∀ x ∈ C, T.p x = T.p u → x = u) ∧
          ∃ x y₀, y₀ ∈ C ∧ x ∈ X₀ ∧ y₀ ∈ X₀ ∧ x ≠ v ∧ y₀ ≠ v ∧ T.p x = u ∧ T.p y₀ = x)) ∧
      (∀ m ∈ X, m ∈ C ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u) ∧ (∀ x ∈ C, x ∉ X → x ≠ u → x ≠ v → demand T.p C x = 0) ∧
      (∀ m ∈ X, demand T.p C m ≤ B) ∧ X.card ≤ 4 * y₁ ^ 2 ∧
      (∀ m ∈ X, 8 * ((C.filter fun c => T.p c = m).card + y₁ ^ 12) ≤ demand T.p C m ∧ y₁ ^ 58 ≤ demand T.p C m) ∧
      y₁ ^ 58 ≤ demand T.p C u ∧ y₁ ^ 58 ≤ demand T.p C v ∧
      (∀ i < N, ∀ k < ℓ, y i k ∈ C ∧ y i k ≠ u ∧ y i k ∉ X₀ ∧ y i k ≠ v ∧ y i k ∉ X) ∧
      (∀ i < N, ∀ k < ℓ, ∀ i' < N, ∀ k' < ℓ, y i k = y i' k' → i = i' ∧ k = k') ∧
      (∀ i < N, ∀ k, k + 1 < ℓ → T.p (y i (k + 1)) = y i k) ∧
      (∀ i < N, ∀ k, k + 1 < ℓ → ∀ x, x ≠ v → T.p x = y i k → x = y i (k + 1)) ∧
      C.card + leafCount G ≤ n + ∑ x ∈ univ \ Lg, pile G x + (5 * B + 8 * (leafParents G).card + y₁ ^ 15) ∧
      ∑ x ∈ Lg.erase b, pile G x ≤ ∑ m ∈ X, demand T.p C m + (5 * B + 8 * (leafParents G).card + y₁ ^ 15) ∧
      n ≤ leafCount G + ℓ * N + ℓ * (4 * y₁ ^ 2 + 5 + 3 * (leafParents G).card) + 1 ∧ ℓ * N + leafCount G ≤ n := by
  rcases exists_orientation ht a₀ b hab with h | ⟨u, v, T, X₀, huv, hX₀, hp1, hp2, hc⟩
  · exact Or.inl h
  refine Or.inr ?_
  have uLg : u ∈ Lg := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have vLg : v ∈ Lg := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
  have hbuv : b = u ∨ b = v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have p58 : 2 ≤ y₁ ^ 58 := le_trans (by omega) (Nat.le_self_pow (n := 58) (by omega) y₁)
  have dLg : ∀ m ∈ Lg, G.degree m ≠ 1 := fun m hm h => by have := hpile m hm; have := pile_le_degree G m; omega
  have hv1 := dLg v vLg
  obtain ⟨Bad, hBad⟩ : ∃ Bad, Bad = Lg.filter fun m => pile G m < 8 * ((inner T m).card + y₁ ^ 12) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Lg.filter fun m => m ∉ X₀ ∧ m ≠ v ∧ m ≠ u ∧ m ∉ Bad := ⟨_, rfl⟩
  have mX : ∀ m, m ∈ X ↔ m ∈ Lg ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u ∧ m ∉ Bad := fun m => by rw [hX, mem_filter]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = insert u (insert v X) := ⟨_, rfl⟩
  have mY : ∀ m, m ∈ Y ↔ m = u ∨ m = v ∨ m ∈ X := fun m => by rw [hY, mem_insert, mem_insert]
  have YLg : Y ⊆ Lg := fun m hm => by
    rcases (mY m).1 hm with rfl | rfl | h
    exacts [uLg, vLg, ((mX m).1 h).1]
  have vY : v ∈ Y := (mY v).2 (Or.inr (Or.inl rfl))
  have uY : u ∈ Y := (mY u).2 (Or.inl rfl)
  have dY : ∀ y ∈ Y, G.degree y ≠ 1 := fun y hy => dLg y (YLg hy)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := core_facts (Y := Y) T hv1
  have cC := card_core (Y := Y) T hv1
  obtain ⟨C, hC⟩ : ∃ C, C = core G Y := ⟨_, rfl⟩
  rw [← hC] at c1 c2 c3 c4 c5 c6 cC
  -- the losses
  have lossBad : ∑ x ∈ Bad, pile G x ≤ 8 * (leafParents G).card + y₁ ^ 15 := by
    have h1 : ∑ x ∈ Bad, pile G x ≤ 8 * (∑ m ∈ Bad, (inner T m).card + Bad.card * y₁ ^ 12) := by
      calc _ ≤ ∑ m ∈ Bad, 8 * ((inner T m).card + y₁ ^ 12) := sum_le_sum fun m hm => by rw [hBad] at hm; exact (mem_filter.1 hm).2.le
        _ = _ := by rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul]
    have h2 := sum_children hn ht T hv1 Bad
    have h3 : Bad.card ≤ 4 * y₁ ^ 2 := by rw [hBad]; exact (card_filter_le _ _).trans hLg
    have h4 := Nat.mul_le_mul_right (y₁ ^ 12) h3
    have h5 : 4 * y₁ ^ 2 * y₁ ^ 12 = 4 * y₁ ^ 14 := by ring
    have h6 : 64 * y₁ ^ 14 ≤ y₁ ^ 15 := by rw [pow_succ' y₁ 14]; exact Nat.mul_le_mul_right _ hy₁
    have h7 : 4 * y₁ ^ 2 ≤ 4 * y₁ ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have loss0 : ∑ x ∈ X₀.erase b, pile G x ≤ 4 * B := by
    refine (sum_le_card_nsmul _ _ B fun x hx => hB x (mem_erase.1 hx).1).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ ((card_erase_le).trans hX₀)
  have lossY : ∑ x ∈ Lg \ Y, pile G x ≤ 4 * B + (8 * (leafParents G).card + y₁ ^ 15) := by
    have h1 : Lg \ Y ⊆ X₀.erase b ∪ Bad := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      rw [mY, mX, not_or, not_or] at h2
      obtain ⟨h2, h3, h4⟩ := h2
      by_cases h5 : x ∈ Bad
      · exact mem_union_right _ h5
      · refine mem_union_left _ (mem_erase.2 ⟨fun e => ?_, Classical.byContradiction fun h6 => h4 ⟨h1, h6, h3, h2, h5⟩⟩)
        rcases hbuv with h | h
        exacts [h2 (e.trans h), h3 (e.trans h)]
    have h2 := sum_union_inter (s₁ := X₀.erase b) (s₂ := Bad) (f := pile G)
    have h3 := sum_le_sum_of_subset (f := pile G) h1
    omega
  have X₀X : ∀ m ∈ X₀, m ∉ X := fun m hm h => ((mX m).1 h).2.1 hm
  have sC : ∀ m ∈ X, demand T.p C m = pile G m := fun m hm => c4 m ((mY m).2 (Or.inr (Or.inr hm)))
  have Xcard : X.card ≤ 4 * y₁ ^ 2 := by rw [hX]; exact (card_filter_le _ _).trans hLg
  -- sections
  obtain ⟨N, y, n1, n2, n3, n4, n5⟩ := exists_bare_sections ht hn T (insert u (X₀ ∪ X)) hℓ
  have nu : T.p u ≠ v → T.p u ∉ Y := fun h1 h2 => by
    rcases (mY _).1 h2 with h | h | h
    · have := T.step u hne; rw [h] at this; exact G.loopless u this
    · exact h1 h
    · exact X₀X _ hp1 h
  refine ⟨u, v, T, C, X₀, X, N, y, ⟨hne, c2 u (dY u uY), c2 v (dY v vY), c1, hp1, hp2⟩, ?_, fun m hm => ?_, fun x _ h1 h2 h3 => c5 x fun h => ?_, fun m hm => ?_,
    Xcard, fun m hm => ?_, ?_, ?_, fun i hi k hk => ?_, n3, n4, n5, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : T.p u = v
    · exact Or.inl h0
    rcases hc with h | h | ⟨x, h1, h2, h3⟩ | ⟨h1, x, hx, y₀, hy₀, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨x, c3 x (by rw [h3]; exact nu h0), h1, h2, h3⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨fun x _ => h1 x, x, y₀, c3 y₀ fun h => ?_, hx, hy₀, h2, h3, h4, h5⟩))
      rw [h5] at h
      rcases (mY _).1 h with h | h | h
      · have := T.step x h2; rw [h4, h] at this; exact G.loopless u this
      · exact h2 h
      · exact X₀X _ hx h
  · obtain ⟨h1, h2, h3, h4, -⟩ := (mX m).1 hm
    exact ⟨c2 m (dLg m h1), h2, h3, h4⟩
  · rcases (mY x).1 h with h | h | h
    exacts [h2 h, h3 h, h1 h]
  · obtain ⟨-, -, h3, h4, -⟩ := (mX m).1 hm
    rw [sC m hm]
    refine hB m fun e => ?_
    rcases hbuv with h | h
    exacts [h4 (e.trans h), h3 (e.trans h)]
  · obtain ⟨h1, -, h3, -, h5⟩ := (mX m).1 hm
    rw [sC m hm]
    refine ⟨?_, hpile m h1⟩
    rw [hBad, mem_filter, not_and, not_lt] at h5
    have h6 := h5 h1
    rcases c6 m h3 with h | h
    · omega
    · exact absurd ((mY m).2 (Or.inr (Or.inr hm))) h
  · rw [c4 u uY]; exact hpile u uLg
  · rw [c4 v vY]; exact hpile v vLg
  · obtain ⟨h1, -, h3, h4⟩ := n2 i hi k hk
    rw [mem_insert, mem_union, not_or, not_or] at h1
    exact ⟨c2 _ (by omega), h1.1, h1.2.1, h3, h1.2.2⟩
  · have h1 := sum_sdiff (f := pile G) (sdiff_subset_sdiff (subset_univ Lg) (le_refl Y))
    have h2 : (univ \ Y) \ (Lg \ Y) = univ \ Lg := by
      ext x; simp only [mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨h3, h4⟩ h5; exact h4 ⟨h5, h3⟩
      · intro h3; exact ⟨fun h4 => h3 (YLg h4), fun h4 => h3 h4.1⟩
    rw [h2] at h1
    omega
  · have h6 : ∑ m ∈ X, demand T.p C m = ∑ x ∈ X, pile G x := sum_congr rfl sC
    rw [h6]
    have h1 : Lg.erase b ⊆ (Lg \ Y) ∪ (X ∪ ({u, v} : Finset (Fin n)).erase b) := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hx
      by_cases h3 : x ∈ Y
      · refine mem_union_right _ ?_
        rcases (mY x).1 h3 with h | h | h
        · exact mem_union_right _ (mem_erase.2 ⟨h1, by simp [h]⟩)
        · exact mem_union_right _ (mem_erase.2 ⟨h1, by simp [h]⟩)
        · exact mem_union_left _ h
      · exact mem_union_left _ (mem_sdiff.2 ⟨h2, h3⟩)
    have h2 : ∑ x ∈ ({u, v} : Finset (Fin n)).erase b, pile G x ≤ 1 * B := by
      refine (sum_le_card_nsmul _ _ B fun x hx => hB x (mem_erase.1 hx).1).trans ?_
      rw [smul_eq_mul, card_erase_of_mem (by rcases hbuv with h | h <;> simp [h]), card_pair hne]
    have h3 := sum_le_sum_of_subset (f := pile G) h1
    have h4 := sum_union_inter (s₁ := Lg \ Y) (s₂ := X ∪ ({u, v} : Finset (Fin n)).erase b) (f := pile G)
    have h5 := sum_union_inter (s₁ := X) (s₂ := ({u, v} : Finset (Fin n)).erase b) (f := pile G)
    omega
  · have h1 : (insert u (X₀ ∪ X)).card ≤ 4 * y₁ ^ 2 + 5 := by
      have := card_insert_le u (X₀ ∪ X); have := card_union_le X₀ X; omega
    have := Nat.mul_le_mul_left ℓ (Nat.add_le_add_right h1 (3 * (leafParents G).card))
    omega
  · have h1 : ((range N ×ˢ range ℓ).image fun w => y w.1 w.2).card = N * ℓ := by
      rw [card_image_of_injOn, card_product, card_range, card_range]
      rintro ⟨i, k⟩ h1 ⟨i', k'⟩ h2 h
      rw [mem_coe, mem_product, mem_range, mem_range] at h1 h2
      obtain ⟨h3, h4⟩ := n3 i h1.1 k h1.2 i' h2.1 k' h2.2 h
      exact Prod.ext h3 h4
    have h2 : ((range N ×ˢ range ℓ).image fun w => y w.1 w.2) ⊆ univ.filter fun x => ¬ G.degree x = 1 := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
      rw [mem_product, mem_range, mem_range] at hw
      exact mem_filter.2 ⟨mem_univ _, by have := (n2 _ hw.1 _ hw.2).2.2.2; omega⟩
    have h3 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n))) fun x => G.degree x = 1
    rw [card_univ, Fintype.card_fin] at h3
    have h4 := card_le_card h2
    have h5 : leafCount G = (univ.filter fun x => G.degree x = 1).card := by unfold leafCount; congr
    rw [h1, mul_comm] at h4
    omega

end LargeTrees.ManyLeaves
