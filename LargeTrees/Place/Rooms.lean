import LargeTrees.Place.Layout

/-!
# Unplaced vertices have at most two placed neighbours

`S` the labelled separator, `S₁ ⊇ S` a coarser sealed set, `Rz` the reserved rooms (unions of components of `G - S₁`).
Outside the rooms a vertex sees at most one vertex of `S` and one distinguished parent; inside a room at most one vertex of
`S₁` and one placed vertex of its cell.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

theorem prev_card {m : ℕ} {G : SimpleGraph (Fin (m+1))} {W A B : Finset (Fin (m+1))} {v : Fin (m+1)}
    (h : ∀ u ∈ W, G.Adj v u → u ∈ A ∨ u ∈ B) (hA : (previous G A v).card ≤ 1) (hB : (previous G B v).card ≤ 1) :
    (previous G W v).card ≤ 2 := by
  have h1 : previous G W v ⊆ previous G A v ∪ previous G B v := fun u hu => by
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    rcases h u h2 ((mem_neighborFinset _ _ _).1 h3) with h4 | h4
    · exact mem_union_left _ (mem_inter.2 ⟨h4, h3⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨h4, h3⟩)
  exact (card_le_card h1).trans ((card_union_le _ _).trans (by omega))

theorem prev_mono {m : ℕ} {G : SimpleGraph (Fin (m+1))} {A B : Finset (Fin (m+1))} {v : Fin (m+1)}
    (h : ∀ u ∈ A, G.Adj v u → u ∈ B) (hB : (previous G B v).card ≤ 1) : (previous G A v).card ≤ 1 := by
  refine (card_le_card fun u hu => ?_).trans hB
  obtain ⟨h2, h3⟩ := mem_inter.1 hu
  exact mem_inter.2 ⟨h u h2 ((mem_neighborFinset _ _ _).1 h3), h3⟩

variable {m n H w : ℕ} {Kx Cx Tx V ρ : Type} [Fintype Kx] [DecidableEq Kx] [Fintype Cx] [DecidableEq Cx] [Fintype Tx]

/-- Rooms and bulk around the separator. `rm v`: room of the vertex `v`. -/
structure Rooms (E : Env m H) (S : Slab m n Kx) (R : Tiles m Cx Tx V) (X X₁ Rz : Finset (Fin (m+1)))
    (rm : Fin (m+1) → ρ) (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)) : Prop where
  s0 : Sealed E.G X
  s1 : Sealed E.G X₁
  xx : X ⊆ X₁
  xy : X ⊆ E.Y₀
  zx : ∀ v ∈ Rz, v ∉ X₁
  cl : ∀ v ∈ Rz, ∀ u, E.G.Adj v u → u ∉ X₁ → u ∈ Rz ∧ rm u = rm v
  yz : ∀ y ∈ E.Y₀, y ∉ X → y ∈ Rz ∧ ∀ u ∈ X₁, E.G.Adj y u → u ∈ X
  cz : ∀ c τ, ∀ v ∈ R.A τ, R.e c v ∈ Rz ∧ ∀ u ∈ X₁, E.G.Adj (R.e c v) u → u ∈ X
  nz : ∀ r ∈ Rr, nb r ∈ Rz ∧ ∀ u ∈ X₁, ¬ E.G.Adj (nb r) u
  -- the bulk
  kz : ∀ k, ∀ v ∈ S.Z k, v ∉ Rz ∧ v ∉ X
  kc : ∀ k, ∀ v ∈ S.Z k, ∀ u, E.G.Adj v u → u ∉ X → u ∉ Rz → u ∈ E.Λᶜ → u ∈ S.Z k
  pp : ∀ v ∉ X, ∀ u ∈ E.PI, ∀ u' ∈ E.PI, E.G.Adj v u → E.G.Adj v u' → u = u'
  -- one connected piece in each room
  one : ∀ T : Finset (Cx × Tx), Set.InjOn Prod.fst (T : Set (Cx × Tx)) → ∀ Q ⊆ Rr, ∀ v ∈ Rz,
    v ∉ E.Y₀ ∪ (T.biUnion fun z => (R.A z.2).image (R.e z.1)) ∪ Q.image nb →
    (previous E.G ((E.Y₀ ∪ (T.biUnion fun z => (R.A z.2).image (R.e z.1)) ∪ Q.image nb).filter
      fun u => u ∈ Rz ∧ rm u = rm v) v).card ≤ 1

omit [Fintype Kx] [DecidableEq Kx] [DecidableEq Cx] [Fintype Tx] in
/-- **Order of the completion.** -/
theorem Rooms.ord {E : Env m H} {S : Slab m n Kx} {R : Tiles m Cx Tx V} {X X₁ Rz : Finset (Fin (m+1))}
    {rm : Fin (m+1) → ρ} {Rr : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)} (h : Rooms E S R X X₁ Rz rm Rr nb) :
    ∀ T : Finset ((Kx × Bool) ⊕ (Cx × Tx)), Set.InjOn (E.all S R w).κ ↑T → ∀ Q ⊆ Rr,
      ∀ v ∈ E.Λᶜ \ (E.Y₀ ∪ T.biUnion (E.all S R w).Z ∪ Q.image nb),
      (previous E.G (E.Y₀ ∪ T.biUnion (E.all S R w).Z ∪ Q.image nb) v).card ≤ 2 := by
  intro T hT Q hQ v hv
  obtain ⟨hvL, hvW⟩ := mem_sdiff.1 hv
  obtain ⟨W, hW⟩ : ∃ W, W = E.Y₀ ∪ T.biUnion (E.all S R w).Z ∪ Q.image nb := ⟨_, rfl⟩
  rw [← hW] at hvW ⊢
  have memW {u} : u ∈ W ↔ u ∈ E.Y₀ ∨ (∃ z o, .inl (z, o) ∈ T ∧ u ∈ (E.all S R w).Z (.inl (z, o))) ∨
      (∃ c τ, .inr (c, τ) ∈ T ∧ ∃ a ∈ R.A τ, R.e c a = u) ∨ ∃ r ∈ Q, nb r = u := by
    rw [hW, mem_union, mem_union, mem_biUnion, mem_image]
    constructor
    · rintro ((h1 | ⟨⟨k, o⟩ | ⟨c, τ⟩, h2, h3⟩) | h1)
      · exact .inl h1
      · exact .inr (.inl ⟨k, o, h2, h3⟩)
      · exact .inr (.inr (.inl ⟨c, τ, h2, mem_image.1 h3⟩))
      · exact .inr (.inr (.inr h1))
    · rintro (h1 | ⟨k, o, h2, h3⟩ | ⟨c, τ, h2, h3⟩ | h1)
      · exact .inl (.inl h1)
      · exact .inl (.inr ⟨_, h2, h3⟩)
      · exact .inl (.inr ⟨_, h2, mem_image.2 h3⟩)
      · exact .inr h1
  have hvX : v ∉ X := fun h1 => hvW (memW.2 (.inl (h.xy h1)))
  have hZ {k o u} (hu : u ∈ (E.all S R w).Z (.inl (k, o))) : u ∈ S.Z k := (Slab.part_sub (z:=(k, o)) hu).1
  by_cases hR : v ∈ Rz
  · -- inside a room
    refine prev_card (A:=X₁) (B:=(E.Y₀ ∪ ((T.preimage Sum.inr Sum.inr_injective.injOn).biUnion fun z =>
      (R.A z.2).image (R.e z.1)) ∪ Q.image nb).filter fun u => u ∈ Rz ∧ rm u = rm v) (fun u hu ha => ?_)
      (h.s1 v (h.zx v hR)) (h.one _ (fun z hz z' hz' he => ?_) Q hQ v hR fun h1 => hvW (memW.2 ?_))
    · by_cases h1 : u ∈ X₁
      · exact .inl h1
      · obtain ⟨h2, h3⟩ := h.cl v hR u ha h1
        refine .inr (mem_filter.2 ⟨?_, h2, h3⟩)
        rcases memW.1 hu with h4 | ⟨k, o, _, h5⟩ | ⟨c, τ, h4, a, h5, rfl⟩ | ⟨r, h4, rfl⟩
        · exact mem_union_left _ (mem_union_left _ h4)
        · exact absurd h2 (h.kz k u (hZ h5)).1
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨(c, τ), mem_preimage.2 h4, mem_image_of_mem _ h5⟩))
        · exact mem_union_right _ (mem_image_of_mem _ h4)
    · have h1 := hT (mem_coe.2 (mem_preimage.1 (mem_coe.1 hz))) (mem_coe.2 (mem_preimage.1 (mem_coe.1 hz')))
        (show Sum.inr z.1 = Sum.inr z'.1 by rw [show z.1 = z'.1 from he])
      exact Sum.inr.inj h1
    · rcases mem_union.1 h1 with h1 | h1
      · rcases mem_union.1 h1 with h1 | h1
        · exact .inl h1
        · obtain ⟨⟨c, τ⟩, h2, h3⟩ := mem_biUnion.1 h1
          exact .inr (.inr (.inl ⟨c, τ, mem_preimage.1 h2, mem_image.1 h3⟩))
      · exact .inr (.inr (.inr (mem_image.1 h1)))
  · -- outside the rooms
    have noR {u} (hu : u ∈ Rz) (hu' : ∀ x ∈ X₁, E.G.Adj u x → x ∈ X) (ha : E.G.Adj v u) : False := by
      by_cases h1 : v ∈ X₁
      · exact hvX (hu' v h1 ha.symm)
      · exact hR (h.cl u hu v ha.symm h1).1
    refine prev_card (A:=X) (B:=E.PI) (fun u hu ha => ?_) (h.s0 v hvX) (card_le_one.2 fun u hu u' hu' => ?_)
    · rcases memW.1 hu with h4 | ⟨k, o, h4, h5⟩ | ⟨c, τ, h4, a, h5, rfl⟩ | ⟨r, h4, rfl⟩
      · by_cases h5 : u ∈ X
        · exact .inl h5
        · obtain ⟨h6, h7⟩ := h.yz u h4 h5
          exact (noR h6 h7 ha).elim
      · cases o
        · have h6 : u ∈ S.Z k ∩ E.PI := h5
          exact .inr (mem_inter.1 h6).2
        · have h6 := h.kc k u (hZ h5) v ha.symm hvX hR hvL
          exact (hvW (memW.2 (.inr (.inl ⟨k, true, h4, h6⟩)))).elim
      · obtain ⟨h6, h7⟩ := h.cz c τ a h5
        exact (noR h6 h7 ha).elim
      · obtain ⟨h6, h7⟩ := h.nz r (hQ h4)
        exact (noR h6 (fun x hx hax => (h7 x hx hax).elim) ha).elim
    · obtain ⟨h1, h2⟩ := mem_inter.1 hu
      obtain ⟨h1', h2'⟩ := mem_inter.1 hu'
      exact h.pp v hvX u h1 u' h1' ((mem_neighborFinset _ _ _).1 h2) ((mem_neighborFinset _ _ _).1 h2')

end LargeTrees.Place
