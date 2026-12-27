import LargeTrees.Rows.JobsAll

/-!
# The reserve from disjoint absorbers
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function Template
open scoped Classical

section
variable {S : Type} [DecidableEq S] {O : Obj S} {n r q h : ℕ} {Sl : Finset (Slot n (r+q))} {Ω : Finset (Ob n (r+q))}
  {t : Slot n (r+q) → Finset (Ob n (r+q))} {e : Cls → Ob n (r+q) → S}

/-- Jobs of a template: a class, a slot and an object of the slot. -/
abbrev Jb (Sl : Finset (Slot n (r+q))) (t : Slot n (r+q) → Finset (Ob n (r+q))) : Type :=
  {x : Cls × Slot n (r+q) × Ob n (r+q) // x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1}

theorem val_biUnion {A : Type} {X : Finset A} {f : A → Finset S} (hf : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (f a) (f b)) :
    (X.biUnion f).val = ∑ a ∈ X, (f a).val := by
  rw [val_eq_sum, sum_biUnion hf]
  exact sum_congr rfl fun a _ => (val_eq_sum _).symm

omit [DecidableEq S] in
theorem sum_jobs (g : Jb Sl t → Multiset S) :
    ∑ T, g T = ∑ j, ∑ s ∈ Sl, ∑ v ∈ t s, if h : s ∈ Sl ∧ v ∈ t s then g ⟨(j, s, v), h⟩ else 0 := by
  let g' (x : Cls × Slot n (r+q) × Ob n (r+q)) : Multiset S := if h : x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1 then g ⟨x, h⟩ else 0
  have h1 : ∑ T, g T = ∑ x ∈ univ.filter (fun x : Cls × Slot n (r+q) × Ob n (r+q) => x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1), g' x := by
    rw [sum_subtype (univ.filter (fun x : Cls × Slot n (r+q) × Ob n (r+q) => x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1))
      (p:=fun x => x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1) (fun x => by rw [mem_filter]; exact and_iff_right (mem_univ _)) g']
    exact sum_congr rfl fun T _ => by dsimp only [g']; rw [dif_pos T.2]
  rw [h1, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ Sl) fun s _ hs => sum_eq_zero fun v _ => if_neg fun h => hs h.1]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_subset (subset_univ (t s)) fun v _ hv => if_neg fun h => hv h.2]
  exact sum_congr rfl fun v hv => if_pos ⟨hs, hv⟩

/-- **Reserve from disjoint sets.** -/
theorem keep_sets (hΩ : ∀ w, .inl w ∈ Ω)
    (ht : ∀ B : Finset (Fin (r+q)), (∀ b ∈ B, r ≤ b.val) → B.card = h → ∃ f : Slot n (r+q) → Ob n (r+q), Set.InjOn f Sl ∧
      (∀ s ∈ Sl, f s ∈ t s) ∧ Sl.image f = Ω \ B.image .inl)
    (he : ∀ j, Set.InjOn (e j) Ω) (hcls : ∀ j, ∀ v ∈ Ω, O.cls (e j v) = j) {K : Cls → Slot n (r+q) → Finset S} {A : Finset S}
    (hK : ∀ x ∈ (univ : Finset Cls) ×ˢ Sl, ∀ y ∈ (univ : Finset Cls) ×ˢ Sl, x ≠ y → Disjoint (K x.1 x.2) (K y.1 y.2))
    (hKA : ∀ j, ∀ s ∈ Sl, Disjoint (K j s) A) {g : Jb Sl t → Finset S} (hgA : ∀ T, g T ⊆ A)
    (hg : ∀ T, O.Flex (g T).val ((K T.1.1 T.1.2.1).val + {e T.1.1 T.1.2.2})) (hd : ∀ T T', T ≠ T' → Disjoint (g T) (g T')) :
    ∃ H : Finset S, H = ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => K x.1 x.2) ∪ univ.biUnion g ∧
      Disjoint (keepR r q Ω e) (keepQ r q e) ∧ ∀ B ⊆ keepQ r q e, (∀ j, O.cnt B.val j = h) →
        H.val + ((keepR r q Ω e).val + (keepQ r q e \ B).val) ∈ O.T := by
  have hdis : Disjoint (((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => K x.1 x.2)) (univ.biUnion g) := by
    rw [disjoint_biUnion_left]
    intro x hx
    rw [disjoint_biUnion_right]
    exact fun T _ => (hKA x.1 x.2 (mem_product.1 hx).2).mono_right (hgA T)
  refine ⟨_, rfl, keep (K:=fun j s => (K j s).val) (g:=fun j s v => if h : s ∈ Sl ∧ v ∈ t s then (g ⟨(j, s, v), h⟩).val else 0)
    hΩ ht he hcls (fun j s hs v hv => ?_) ?_⟩
  · dsimp only
    rw [dif_pos ⟨hs, hv⟩]
    exact hg ⟨(j, s, v), hs, hv⟩
  · rw [val_union hdis, val_biUnion hK, val_biUnion fun T _ T' _ h => hd T T' h, sum_product, sum_jobs fun T => (g T).val, ← sum_add_distrib]

end

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ}
  {ε c₀ c₁ c₂ τ cd ca β t₀ : ℝ} {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}
  {n a b h : ℕ} {Sl : Finset (Slot n (a+b))} {Ω : Finset (Ob n (a+b))} {t : Slot n (a+b) → Finset (Ob n (a+b))} {e : Cls → Ob n (a+b) → Md C m}

theorem card_jobs {M : ℕ} (h3 : ∀ s, (t s).card ≤ 3) (hS : Sl.card ≤ M) : Fintype.card (Jb Sl t) ≤ 18 * M := by
  rw [Fintype.card_subtype]
  have h1 : (univ.filter fun x : Cls × Slot n (a+b) × Ob n (a+b) => x.2.1 ∈ Sl ∧ x.2.2 ∈ t x.2.1) ⊆
      (univ : Finset Cls) ×ˢ (Sl.sigma t).image (fun y => (y.1, y.2)) := fun x hx => by
    have := (mem_filter.1 hx).2
    exact mem_product.2 ⟨mem_univ _, mem_image.2 ⟨⟨x.2.1, x.2.2⟩, mem_sigma.2 this, rfl⟩⟩
  have h2 : (Sl.sigma t).card ≤ M * 3 := by
    rw [card_sigma]
    exact (sum_le_card_nsmul _ _ 3 fun s _ => h3 s).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right 3 hS)
  have h4 : (univ : Finset Cls).card = 6 := rfl
  have := (card_le_card h1).trans (card_product _ _).le
  have h5 := card_image_le (s:=Sl.sigma t) (f:=fun y => (y.1, y.2))
  rw [h4] at this
  omega

/-- **Reserve for a medium pile.** The companions and gadgets make every small balanced part of `keepQ` removable. -/
theorem Env.reserve {As : Finset (Nm m)} (hE : Env u θ G p l r ε c₀ lo hi Δ As Y X Uc c₁ c₂ τ) (hm : 1 ≤ m) (hΩ : ∀ w, .inl w ∈ Ω)
    (ht : ∀ B : Finset (Fin (a+b)), (∀ i ∈ B, a ≤ i.val) → B.card = h → ∃ f : Slot n (a+b) → Ob n (a+b), Set.InjOn f Sl ∧
      (∀ s ∈ Sl, f s ∈ t s) ∧ Sl.image f = Ω \ B.image .inl)
    (he : ∀ j, Set.InjOn (e j) Ω) (hcls : ∀ j, ∀ v ∈ Ω, (med u).cls (e j v) = j) {K : Cls → Slot n (a+b) → Finset (Md C m)}
    (hK : ∀ x ∈ (univ : Finset Cls) ×ˢ Sl, ∀ y ∈ (univ : Finset Cls) ×ˢ Sl, x ≠ y → Disjoint (K x.1 x.2) (K y.1 y.2))
    (hKA : ∀ j, ∀ s ∈ Sl, Disjoint (K j s) (gav Y X Uc)) {tc : Jb Sl t → C} {tl td : Jb Sl t → Fin (m+1)}
    (hT : ∀ T, (K T.1.1 T.1.2.1).val + {e T.1.1 T.1.2.2} = ({pc (tc T)} + {lb (tl T)} + {ln (td T)} : Multiset (Md C m)))
    (hj : ∀ T, JobOk u θ G l As Y X Uc τ cd ca (u (tc T)) (tl T) (td T)) (hcd : 0 < cd) (hca : 0 < ca)
    (hc : Charges u θ G l β tl td) (hθ : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀)
    (hs : ((5 + 6*l : ℕ) : ℝ) * ((Fintype.card (Jb Sl t) * (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ)) + 9 * β +
      6 * (l * (3 * β + Fintype.card (Jb Sl t) * t₀))) / (cd * ca * c₂^2)) ≤ 1/4) :
    ∃ H : Finset (Md C m), H ⊆ ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => K x.1 x.2) ∪ gav Y X Uc ∧
      ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => K x.1 x.2) ⊆ H ∧
      (H \ ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => K x.1 x.2)).card ≤ Fintype.card (Jb Sl t) * (5 + 6*l) ∧
      Disjoint (keepR a b Ω e) (keepQ a b e) ∧ ∀ B ⊆ keepQ a b e, (∀ j, (med u).cnt B.val j = h) →
        H.val + ((keepR a b Ω e).val + (keepQ a b e \ B).val) ∈ (med u).T := by
  obtain ⟨s, h1, h2⟩ := hE.absorbers hm hj hcd hca hc hθ ht0 hs
  obtain ⟨H, h3, h4, h5⟩ := keep_sets hΩ ht he hcls hK hKA (g:=s) (fun T => (h1 T).1) (fun T => by rw [hT T]; exact (h1 T).2.1) h2
  refine ⟨H, ?_, ?_, ?_, h4, h5⟩
  · rw [h3]; exact union_subset_union_right (biUnion_subset.2 fun T _ => (h1 T).1)
  · rw [h3]; exact subset_union_left
  · rw [h3]
    refine (card_le_card (t:=univ.biUnion s) fun x hx => ?_).trans (card_biUnion_le.trans ?_)
    · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      exact (mem_union.1 hx1).resolve_left hx2
    · exact (sum_le_card_nsmul _ _ (5 + 6*l) fun T _ => (h1 T).2.2).trans (by rw [smul_eq_mul, card_univ])

end LargeTrees.Rows
