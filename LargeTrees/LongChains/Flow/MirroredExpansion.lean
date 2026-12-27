import LargeTrees.LongChains.Flow.Expander

/-!
# Classes 3/4: expansion for mirrored pairs

Units `(x, β)`: unit `x` of the half `β`. Links from `(x, β)` to `(σ k x, !β)` for 24 permutations and `24 + n` times from `(x, β)` to `(x, !β)`: they always join the two halves.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

private theorem card_prod_bool_le {v : ℕ} (U : Finset (Fin v × Bool)) :
    U.card ≤ 2 * (univ.filter fun x : Fin v => (x, false) ∈ U).card +
      (univ.filter fun x : Fin v => ¬ ((x, false) ∈ U ↔ (x, true) ∈ U)).card := by
  have hcard : U.card = (univ.filter fun x : Fin v => (x, false) ∈ U).card +
      (univ.filter fun x : Fin v => (x, true) ∈ U).card := by
    have hd : Disjoint ((univ.filter fun x : Fin v => (x, false) ∈ U).image fun x => (x, false))
        ((univ.filter fun x : Fin v => (x, true) ∈ U).image fun x => (x, true)) := by
      refine disjoint_left.2 fun p hp₀ hp₁ => ?_
      rcases mem_image.1 hp₀ with ⟨x₀, _, rfl⟩
      rcases mem_image.1 hp₁ with ⟨x₁, _, h⟩
      try dsimp only at h
      exact Bool.true_eq_false_eq_False (Prod.mk.inj h).2
    have hu : U = (univ.filter fun x : Fin v => (x, false) ∈ U).image (fun x => (x, false)) ∪
        (univ.filter fun x : Fin v => (x, true) ∈ U).image (fun x => (x, true)) := by
      ext ⟨x, b⟩
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        cases b
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩) <;> rw [← h] <;> exact hy
    calc U.card
        = ((univ.filter fun x : Fin v => (x, false) ∈ U).image (fun x => (x, false)) ∪
            (univ.filter fun x : Fin v => (x, true) ∈ U).image (fun x => (x, true))).card :=
          congrArg card hu
      _ = ((univ.filter fun x : Fin v => (x, false) ∈ U).image (fun x => (x, false))).card +
            ((univ.filter fun x : Fin v => (x, true) ∈ U).image (fun x => (x, true))).card :=
          card_union_of_disjoint hd
      _ = _ := by
          rw [card_image_of_injective (f := fun x : Fin v => (x, false)) _ (fun _ _ h => (Prod.mk.inj h).1),
            card_image_of_injective (f := fun x : Fin v => (x, true)) _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hsub : (univ.filter fun x : Fin v => (x, true) ∈ U) ⊆
      (univ.filter fun x : Fin v => (x, false) ∈ U) ∪
      (univ.filter fun x : Fin v => ¬ ((x, false) ∈ U ↔ (x, true) ∈ U)) := by
    intro x hx
    have hxt : (x, true) ∈ U := (mem_filter.1 hx).2
    refine mem_union.2 ?_
    by_cases h0 : (x, false) ∈ U
    · exact Or.inl (mem_filter.2 ⟨mem_univ x, h0⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ x, fun heq => h0 (heq.2 hxt)⟩)
  have hle : (univ.filter fun x : Fin v => (x, true) ∈ U).card ≤
      (univ.filter fun x : Fin v => (x, false) ∈ U).card +
      (univ.filter fun x : Fin v => ¬ ((x, false) ∈ U ↔ (x, true) ∈ U)).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  omega

private theorem card_compl_prod_bool_le {v : ℕ} (T : Finset (Fin v × Bool)) :
    Tᶜ.card ≤ 2 * ((univ.filter fun x : Fin v => (x, false) ∈ T)ᶜ).card +
      (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)).card := by
  have h1 : (univ.filter fun x : Fin v => (x, false) ∈ Tᶜ) =
      (univ.filter fun x : Fin v => (x, false) ∈ T)ᶜ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_compl]
  have h2 : (univ.filter fun x : Fin v => ¬ ((x, false) ∈ Tᶜ ↔ (x, true) ∈ Tᶜ)) =
      univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_compl, not_iff_not]
  have h := card_prod_bool_le Tᶜ
  rw [h1, h2] at h
  exact h

private theorem card_cross_vert {v : ℕ} (n : ℕ) (T : Finset (Fin v × Bool)) :
    (univ.filter fun p : Fin (24 + n) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card =
      (24 + n) * (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)).card := by
  have h : (univ.filter fun p : Fin (24 + n) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)) =
      (univ : Finset (Fin (24 + n))) ×ˢ
        (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
  rw [h, card_product, card_univ, Fintype.card_fin]

private theorem card_le_cross_add_delta {v : ℕ} (σ : Fin 24 → Equiv.Perm (Fin v))
    (hσ : ∀ S : Finset (Fin v), 2 * S.card ≤ v →
      S.card ≤ (univ.filter fun p : Fin 24 × Fin v => p.2 ∈ S ∧ σ p.1 p.2 ∉ S).card)
    (T : Finset (Fin v × Bool)) (S : Finset (Fin v)) (hS2 : 2 * S.card ≤ v)
    (hS : ∀ x y : Fin v, x ∈ S → y ∉ S → ¬ ((x, false) ∈ T ↔ (y, false) ∈ T)) :
    S.card ≤ (univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card +
      24 * (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)).card := by
  have hexp := hσ S hS2
  have hsub : (univ.filter fun p : Fin 24 × Fin v => p.2 ∈ S ∧ σ p.1 p.2 ∉ S) ⊆
      (univ.filter fun p : Fin 24 × Fin v => ¬ ((p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)) ∪
      (univ.filter fun p : Fin 24 × Fin v => ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)) := by
    intro p hp
    have hp' : p.2 ∈ S ∧ σ p.1 p.2 ∉ S := (mem_filter.1 hp).2
    have hflip := hS p.2 (σ p.1 p.2) hp'.1 hp'.2
    refine mem_union.2 ?_
    by_cases heq : (σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T
    · exact Or.inl (mem_filter.2 ⟨mem_univ p, fun h => hflip (h.trans heq.symm)⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ p, heq⟩)
  have hleft : (univ.filter fun p : Fin 24 × Fin v => ¬ ((p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)).card ≤
      (univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card := by
    refine card_le_card_of_injOn (fun p : Fin 24 × Fin v => (p.1, p.2, false)) ?_ ?_
    · intro p hp
      have hp' : ¬ ((p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T) := (mem_filter.1 hp).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      exact hp'
    · intro p₁ _ p₂ _ h
      have h' : (p₁.1, p₁.2, false) = (p₂.1, p₂.2, false) := h
      exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).1
  have hright : (univ.filter fun p : Fin 24 × Fin v => ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)).card =
      24 * (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)).card := by
    have hbij : (univ.filter fun p : Fin 24 × Fin v => ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)).card =
        ((univ : Finset (Fin 24)) ×ˢ (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T))).card := by
      refine card_nbij' (fun p : Fin 24 × Fin v => (p.1, σ p.1 p.2))
          (fun q : Fin 24 × Fin v => (q.1, (σ q.1).symm q.2)) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' : ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T) := (mem_filter.1 hp).2
        exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp'⟩⟩
      · intro q hq
        have hq' : ¬ ((q.2, false) ∈ T ↔ (q.2, true) ∈ T) := (mem_filter.1 (mem_product.1 hq).2).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        show ¬ ((σ q.1 ((σ q.1).symm q.2), false) ∈ T ↔ (σ q.1 ((σ q.1).symm q.2), true) ∈ T)
        rw [Equiv.apply_symm_apply]
        exact hq'
      · intro p _
        show (p.1, (σ p.1).symm (σ p.1 p.2)) = p
        exact Prod.ext rfl (Equiv.symm_apply_apply (σ p.1) p.2)
      · intro q _
        show (q.1, σ q.1 ((σ q.1).symm q.2)) = q
        exact Prod.ext rfl (Equiv.apply_symm_apply (σ q.1) q.2)
    rw [hbij, card_product, card_univ, Fintype.card_fin]
  calc
    S.card ≤ (univ.filter fun p : Fin 24 × Fin v => p.2 ∈ S ∧ σ p.1 p.2 ∉ S).card := hexp
    _ ≤ ((univ.filter fun p : Fin 24 × Fin v => ¬ ((p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)) ∪
          (univ.filter fun p : Fin 24 × Fin v => ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T))).card :=
        card_le_card hsub
    _ ≤ (univ.filter fun p : Fin 24 × Fin v => ¬ ((p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)).card +
          (univ.filter fun p : Fin 24 × Fin v => ¬ ((σ p.1 p.2, false) ∈ T ↔ (σ p.1 p.2, true) ∈ T)).card :=
        card_union_le _ _
    _ ≤ _ := Nat.add_le_add hleft hright.le

/-- **Expansion of mirrored pairs.** -/
theorem double_expander (v n : ℕ) : ∃ σ : Fin 24 → Equiv.Perm (Fin v), ∀ T : Finset (Fin v × Bool),
    min T.card Tᶜ.card ≤ 4 * ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card +
      (univ.filter fun p : Fin (24+n) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card) := by
  obtain ⟨σ, hσ⟩ := exists_expander v
  refine ⟨σ, fun T => ?_⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Fin v), T₀ = univ.filter fun x => (x, false) ∈ T := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = (univ.filter fun x : Fin v => ¬ ((x, false) ∈ T ↔ (x, true) ∈ T)).card := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, c₁ = (univ.filter fun p : Fin 24 × Fin v × Bool =>
      ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℕ, c₂ = (univ.filter fun p : Fin (24+n) × Fin v =>
      ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card := ⟨_, rfl⟩
  have hc₂_eq : c₂ = (24 + n) * δ := by rw [hc₂, hδ, card_cross_vert]
  have h24 : 24 * δ ≤ c₂ := by
    rw [hc₂_eq]
    exact Nat.mul_le_mul_right δ (Nat.le_add_right 24 n)
  rw [← hc₁, ← hc₂]
  obtain ⟨S, hS2, hS_flip, hmin⟩ : ∃ S : Finset (Fin v), 2 * S.card ≤ v ∧
      (∀ x y : Fin v, x ∈ S → y ∉ S → ¬ ((x, false) ∈ T ↔ (y, false) ∈ T)) ∧
      min T.card Tᶜ.card ≤ 2 * S.card + δ := by
    by_cases hle : 2 * T₀.card ≤ v
    · refine ⟨T₀, hle, fun x y hx hy => ?_, (min_le_left _ _).trans ?_⟩
      · rw [hT₀] at hx hy
        have hx' : (x, false) ∈ T := (mem_filter.1 hx).2
        have hy' : (y, false) ∉ T := fun h => hy (mem_filter.2 ⟨mem_univ y, h⟩)
        exact fun heq => hy' (heq.1 hx')
      · rw [hT₀, hδ]
        exact card_prod_bool_le T
    · have hcompl : T₀.card + T₀ᶜ.card = v := (card_add_card_compl T₀).trans (Fintype.card_fin v)
      refine ⟨T₀ᶜ, by omega, fun x y hx hy => ?_, (min_le_right _ _).trans ?_⟩
      · rw [hT₀] at hx hy
        have hx' : (x, false) ∉ T := fun h => (mem_compl.1 hx) (mem_filter.2 ⟨mem_univ x, h⟩)
        have hy' : (y, false) ∈ T := (mem_filter.1 (not_mem_compl.1 hy)).2
        exact fun heq => hx' (heq.2 hy')
      · rw [hT₀, hδ]
        exact card_compl_prod_bool_le T
  have hS := card_le_cross_add_delta σ hσ T S hS2 hS_flip
  rw [← hc₁, ← hδ] at hS
  omega
end LargeTrees.LongChains
