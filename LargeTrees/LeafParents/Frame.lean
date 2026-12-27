import LargeTrees.Place.BulkLengths
import LargeTrees.Struct.Cut

/-!
# The bulk around a separator

`Frame`: a labelled sealed separator `X`, reserved rooms `Rz`, omitted classes `O` of the cut and the leaves `Λ` of the
distinguished parents. `slab`: the remaining classes as bulk of a layout, with exact counts of vertices and edges.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Struct
open scoped Classical

/-- Edges of a disjoint union. -/
theorem internal_union {m : ℕ} {G : SimpleGraph (Fin (m+1))} {A : Finset (Fin (m+1))} : ∀ B : Finset (Fin (m+1)), Disjoint A B →
    (internal G (A ∪ B)).card = (internal G A).card + (internal G B).card + ∑ v ∈ B, (previous G A v).card := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _; simp [internal]
  | insert v B hv ih =>
    intro h
    rw [disjoint_insert_right] at h
    have h1 : v ∉ A ∪ B := fun h1 => (mem_union.1 h1).elim h.1 hv
    have h2 : previous G (A ∪ B) v = previous G A v ∪ previous G B v := union_inter_distrib_right _ _ _
    have h3 : Disjoint (previous G A v) (previous G B v) := h.2.mono inter_subset_left inter_subset_left
    rw [union_insert, internal_add h1, internal_add hv, sum_insert hv, ih h.2, h2, card_union_of_disjoint h3]
    omega

variable {m n H L : ℕ}

/-- Vertices of the bulk. -/
def Blk (E : Env m H) (X Rz O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.filter fun v => v ∉ X ∧ v ∉ Rz ∧ v ∉ E.Λ ∧ rep v ∉ O

/-- Omitted vertices. -/
def Omt (X O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.filter fun v => v ∉ X ∧ rep v ∈ O

/-- Separator, reserved rooms, omitted classes and distinguished parents. -/
structure Frame (E : Env m H) (X Rz O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) (L A : ℕ) : Prop where
  tree : E.G.IsTree
  xs : Sealed E.G X
  cut : Cut E.G X L rep
  xy : X ⊆ E.Y₀
  xne : X.Nonempty
  xA : ∀ y ∈ X, (E.f₀ y).val ≤ A
  yz : ∀ y ∈ E.Y₀, y ∉ X → y ∈ Rz ∧ ∀ u, E.G.Adj y u → u ∈ Rz ∨ u ∈ X
  zx : ∀ v ∈ Rz, v ∉ X
  zs : ∀ v ∈ Rz, (previous E.G Rzᶜ v).card ≤ 1
  pen : Pendant E.G E.Λ E.par
  lx : ∀ v ∈ E.Λ, v ∉ X ∧ v ∉ Rz
  px : ∀ v ∈ E.Λ, E.par v ∉ X ∧ E.par v ∉ Rz ∧ rep (E.par v) ∉ O
  pp : ∀ v ∉ X, ∀ u ∈ E.PI, ∀ u' ∈ E.PI, E.G.Adj v u → E.G.Adj v u' → u = u'
  ind : ∀ u ∈ E.PI, ∀ u' ∈ E.PI, ¬ E.G.Adj u u'
  gap : ∀ v ∈ Blk E X Rz O rep, ∀ y ∈ X, E.G.Adj v y → ¬ E.cov v y → E.C.B ≤ (E.f₀ y).val
  ctj : ∀ v, v ∉ E.PI → ∀ j, E.ct v = some j → ∃ y ∈ X, E.G.Adj v y ∧ (E.f₀ y).val = E.C.a j
  dep0 : E.C.dep = true → ∀ v ∈ E.PI, ∃ y ∈ X, E.G.Adj v y ∧ (E.f₀ y).val = 0

namespace Frame
variable {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ}

theorem mem_blk {v : Fin (m+1)} : v ∈ Blk E X Rz O rep ↔ v ∉ X ∧ v ∉ Rz ∧ v ∉ E.Λ ∧ rep v ∉ O := by
  unfold Blk; simp only [mem_filter, mem_univ, true_and]

theorem mem_omt {v : Fin (m+1)} : v ∈ Omt X O rep ↔ v ∉ X ∧ rep v ∈ O := by
  unfold Omt; simp only [mem_filter, mem_univ, true_and]

variable (h : Frame E X Rz O rep L A)
include h

theorem pi_blk {u : Fin (m+1)} (hu : u ∈ E.PI) : u ∈ Blk E X Rz O rep := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
  obtain ⟨h1, h2, h3⟩ := h.px v hv
  exact mem_blk.2 ⟨h1, h2, h.pen.out v hv, h3⟩

theorem pi_card : E.PI.card = E.Λ.card := card_image_of_injOn h.pen.inj

/-- Placed neighbours of a bulk vertex lie in the separator. -/
theorem nb {v y : Fin (m+1)} (hv : v ∈ Blk E X Rz O rep) (hy : y ∈ E.Y₀) (ha : E.G.Adj v y) : y ∈ X := by
  by_contra h1
  obtain ⟨h2, h3, _⟩ := mem_blk.1 hv
  exact ((h.yz y hy h1).2 v ha.symm).elim h3 h2

theorem nbs_eq {v : Fin (m+1)} (hv : v ∈ Blk E X Rz O rep) : E.nbs v = previous E.G X v := by
  ext y
  unfold Env.nbs previous
  rw [mem_filter, mem_inter, mem_neighborFinset]
  exact ⟨fun h1 => ⟨h.nb hv h1.1 h1.2, h1.2⟩, fun h1 => ⟨h.xy h1.1, h1.2⟩⟩

theorem nbs_le {v : Fin (m+1)} (hv : v ∈ Blk E X Rz O rep) : (E.nbs v).card ≤ 1 := by
  rw [h.nbs_eq hv]; exact h.xs v (mem_blk.1 hv).1

/-- Adjacent bulk vertices lie in one class. -/
theorem same {u v : Fin (m+1)} (hu : u ∈ Blk E X Rz O rep) (hv : v ∈ Blk E X Rz O rep) (ha : E.G.Adj u v) : rep u = rep v :=
  h.cut.same u (mem_blk.1 hu).1 v (mem_blk.1 hv).1 ha

/-- Neighbours of a bulk vertex. -/
theorem nbr {u v : Fin (m+1)} (hu : u ∈ Blk E X Rz O rep) (ha : E.G.Adj u v) (h1 : v ∉ X) (h2 : v ∉ Rz) (h3 : v ∉ E.Λ) :
    v ∈ Blk E X Rz O rep := by
  refine mem_blk.2 ⟨h1, h2, h3, ?_⟩
  rw [← h.cut.same u (mem_blk.1 hu).1 v h1 ha]; exact (mem_blk.1 hu).2.2.2

/-! ### Counts -/

theorem c1 : (Blk E X Rz O rep).card + E.Λ.card + Rz.card + X.card ≤ m+1 := by
  have h1 : Disjoint (Blk E X Rz O rep) E.Λ := disjoint_left.2 fun v hv => (mem_blk.1 hv).2.2.1
  have h2 : Disjoint (Blk E X Rz O rep ∪ E.Λ) Rz := disjoint_left.2 fun v hv =>
    (mem_union.1 hv).elim (fun h1 => (mem_blk.1 h1).2.1) fun h1 => (h.lx v h1).2
  have h3 : Disjoint (Blk E X Rz O rep ∪ E.Λ ∪ Rz) X := disjoint_left.2 fun v hv =>
    (mem_union.1 hv).elim (fun h1 => (mem_union.1 h1).elim (fun h1 => (mem_blk.1 h1).1) fun h1 => (h.lx v h1).1) (h.zx v)
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2, ← card_union_of_disjoint h3]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Edges inside the bulk and from the bulk to the separator. -/
theorem edges : (internal E.G (Blk E X Rz O rep)).card + ∑ v ∈ Blk E X Rz O rep, (E.nbs v).card + E.Λ.card ≤ m ∧
    m ≤ (internal E.G (Blk E X Rz O rep)).card + ∑ v ∈ Blk E X Rz O rep, (E.nbs v).card + E.Λ.card + X.card +
      2*(Rz.card + (Omt X O rep).card) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Blk E X Rz O rep := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Rz ∪ (Omt X O rep \ E.Λ) := ⟨_, rfl⟩
  have hs : ∑ v ∈ Blk E X Rz O rep, (E.nbs v).card = ∑ v ∈ B, (previous E.G X v).card := by
    rw [hB]; exact sum_congr rfl fun v hv => by rw [h.nbs_eq hv]
  rw [hs, ← hB]
  have d1 : Disjoint X B := disjoint_left.2 fun v h1 h2 => (mem_blk.1 (hB ▸ h2)).1 h1
  have d2 : Disjoint (X ∪ B) E.Λ := disjoint_left.2 fun v h1 h2 =>
    (mem_union.1 h1).elim (h.lx v h2).1 fun h1 => (mem_blk.1 (hB ▸ h1)).2.2.1 h2
  have wB {v} (hv : v ∈ W) (h1 : v ∈ B) : False := by
    obtain ⟨h2, h3, h4, h5⟩ := mem_blk.1 (hB ▸ h1)
    rcases mem_union.1 (hW ▸ hv) with h6 | h6
    · exact h3 h6
    · exact h5 (mem_omt.1 (mem_sdiff.1 h6).1).2
  have wX {v} (hv : v ∈ W) : v ∉ X := by
    rcases mem_union.1 (hW ▸ hv) with h6 | h6
    · exact h.zx v h6
    · exact (mem_omt.1 (mem_sdiff.1 h6).1).1
  have wL {v} (hv : v ∈ W) : v ∉ E.Λ := by
    rcases mem_union.1 (hW ▸ hv) with h6 | h6
    · exact fun h7 => (h.lx v h7).2 h6
    · exact (mem_sdiff.1 h6).2
  have d3 : Disjoint (X ∪ B ∪ E.Λ) W := disjoint_left.2 fun v h1 h2 => by
    rcases mem_union.1 h1 with h1 | h1
    · exact (mem_union.1 h1).elim (wX h2) (wB h2)
    · exact wL h2 h1
  have hU : X ∪ B ∪ E.Λ ∪ W = univ := by
    refine eq_univ_of_forall fun v => ?_
    rw [hB, hW]
    simp only [mem_union, mem_blk, mem_omt, mem_sdiff]; tauto
  have e1 := internal_union (G:=E.G) W d3
  have e2 := internal_union (G:=E.G) E.Λ d2
  have e3 := internal_union (G:=E.G) B d1
  rw [hU] at e1
  have e4 : (internal E.G univ).card = m := by
    have h1 : internal E.G univ = E.G.edgeFinset := by
      ext a
      unfold internal
      rw [mem_inter]
      exact and_iff_left (mem_sym2_iff.2 fun _ _ => mem_univ _)
    rw [h1]
    have h2 := h.tree.card_edgeFinset
    rw [Fintype.card_fin] at h2
    omega
  have e5 : (internal E.G E.Λ).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_not_mem]
    intro a ha
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 ha
      rw [h.pen.only i h2 j h1] at h3
      exact h.pen.out i h2 h3
  have e6 : ∑ v ∈ E.Λ, (previous E.G (X ∪ B) v).card = E.Λ.card := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun v hv => card_eq_one.2 ⟨E.par v, ?_⟩
    ext u
    rw [mem_singleton]
    constructor
    · intro hu
      exact h.pen.only v hv u ((mem_neighborFinset _ _ _).1 (mem_inter.1 hu).2)
    · rintro rfl
      exact mem_inter.2 ⟨mem_union_right _ (hB ▸ h.pi_blk (mem_image_of_mem _ hv)), (mem_neighborFinset _ _ _).2 (h.pen.adj v hv)⟩
  have e7 : ∑ w ∈ W, (previous E.G (X ∪ B ∪ E.Λ) w).card ≤ W.card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun w hw => ?_
    rcases mem_union.1 (hW ▸ hw) with h6 | h6
    · refine le_trans (card_le_card fun u hu => ?_) (h.zs w h6)
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      refine mem_inter.2 ⟨mem_compl.2 fun h3 => ?_, h2⟩
      exact disjoint_left.1 d3 h1 (hW ▸ mem_union_left _ h3)
    · refine le_trans (card_le_card fun u hu => ?_) (h.xs w (wX hw))
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      have ha := (mem_neighborFinset _ _ _).1 h2
      refine mem_inter.2 ⟨?_, h2⟩
      rcases mem_union.1 h1 with h1 | h1
      · rcases mem_union.1 h1 with h1 | h1
        · exact h1
        · obtain ⟨g1, _, _, g4⟩ := mem_blk.1 (hB ▸ h1)
          rw [← h.cut.same w (wX hw) u g1 ha] at g4
          exact (g4 (mem_omt.1 (mem_sdiff.1 h6).1).2).elim
      · have g1 := h.pen.only u h1 w ha.symm
        exact (wB hw (hB ▸ g1 ▸ h.pi_blk (mem_image_of_mem _ h1))).elim
  have e8 : (internal E.G W).card ≤ W.card := by
    rcases W.eq_empty_or_nonempty with h1 | h1
    · rw [h1]; simp [internal]
    · have := internal_le h.tree h1; omega
  have e9 : (internal E.G X).card + 1 ≤ X.card := internal_le h.tree h.xne
  have e10 : W.card ≤ Rz.card + (Omt X O rep).card := by
    rw [hW]; exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card sdiff_subset) _)
  omega

/-! ### Tilted pairs -/

/-- Few vertices outside the rooms have a neighbour inside. -/
theorem near : (univ.filter fun v => v ∉ Rz ∧ ∃ u ∈ Rz, E.G.Adj v u).card ≤ Rz.card := by
  have h1 (v) : ∃ u, (v ∉ Rz ∧ ∃ u ∈ Rz, E.G.Adj v u) → u ∈ Rz ∧ E.G.Adj v u := by
    by_cases h1 : v ∉ Rz ∧ ∃ u ∈ Rz, E.G.Adj v u
    · obtain ⟨_, u, hu⟩ := h1; exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h2 => (h1 h2).elim⟩
  choose g hg using h1
  refine card_le_card_of_injOn g (fun v hv => (hg v (mem_filter.1 (mem_coe.1 hv)).2).1) fun v hv v' hv' he => ?_
  have h2 := (mem_filter.1 (mem_coe.1 hv)).2
  have h3 := (mem_filter.1 (mem_coe.1 hv')).2
  obtain ⟨g1, g2⟩ := hg v h2
  obtain ⟨_, g4⟩ := hg v' h3
  rw [← he] at g4
  exact card_le_one.1 (h.zs _ g1) _ (mem_inter.2 ⟨mem_compl.2 h2.1, (mem_neighborFinset _ _ _).2 g2.symm⟩)
    _ (mem_inter.2 ⟨mem_compl.2 h3.1, (mem_neighborFinset _ _ _).2 g4.symm⟩)

theorem exists_D {D₀ : Finset (Fin (m+1))} {μ : Fin (m+1) → Fin (m+1)} (dx : ∀ v ∈ D₀, v ∉ X ∧ μ v ∉ X ∧ E.G.Adj v (μ v))
    (inj : Set.InjOn μ (D₀ : Set (Fin (m+1)))) : ∃ (cl : Fin (m+1) → Bool) (D : Finset (Fin (m+1))), D ⊆ D₀ ∧
    (∀ x y, E.G.Adj x y → cl x ≠ cl y) ∧
    (∀ v ∈ D, v ∈ Blk E X Rz O rep ∧ v ∉ E.PI ∧ μ v ∈ Blk E X Rz O rep ∧ μ v ∉ E.PI ∧ cl v = true ∧ cl (μ v) = false ∧
      ∀ u ∈ Rz, ¬ E.G.Adj v u) ∧
    D₀.card ≤ 2*D.card + 3*Rz.card + 2*(Omt X O rep).card + 4*E.Λ.card := by
  obtain ⟨z, _⟩ := h.xne
  obtain ⟨col, hcol⟩ := Supply.Box.bipartition h.tree z
  obtain ⟨Tr, hTr⟩ : ∃ Tr, Tr = Rz ∪ Omt X O rep ∪ E.PI ∪ E.Λ := ⟨_, rfl⟩
  have trc : Tr.card ≤ Rz.card + (Omt X O rep).card + 2*E.Λ.card := by
    rw [hTr]
    have h1 := card_union_le (Rz ∪ Omt X O rep ∪ E.PI) E.Λ
    have h2 := card_union_le (Rz ∪ Omt X O rep) E.PI
    have h3 := card_union_le Rz (Omt X O rep)
    rw [h.pi_card] at h2; omega
  have nt {v} (hx : v ∉ X) (hv : v ∉ Tr) : v ∈ Blk E X Rz O rep ∧ v ∉ E.PI := by
    rw [hTr] at hv
    simp only [mem_union, not_or, mem_omt] at hv
    exact ⟨mem_blk.2 ⟨hx, hv.1.1.1, hv.2, fun h1 => hv.1.1.2 ⟨hx, h1⟩⟩, hv.1.2⟩
  let N := univ.filter fun v => v ∉ Rz ∧ ∃ u ∈ Rz, E.G.Adj v u
  let D₁ := D₀.filter fun v => v ∉ Tr ∧ μ v ∉ Tr ∧ v ∉ N
  have c1 : D₀.card ≤ D₁.card + 2*Tr.card + Rz.card := by
    have h1 : D₀ ⊆ D₁ ∪ Tr ∪ D₀.filter (fun v => μ v ∈ Tr) ∪ N := fun v hv => by
      by_cases a1 : v ∈ Tr
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ a1))
      by_cases a2 : μ v ∈ Tr
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, a2⟩))
      by_cases a3 : v ∈ N
      · exact mem_union_right _ a3
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv, a1, a2, a3⟩)))
    have h2 : (D₀.filter fun v => μ v ∈ Tr).card ≤ Tr.card :=
      card_le_card_of_injOn μ (fun v hv => (mem_filter.1 (mem_coe.1 hv)).2) (inj.mono fun v hv => (mem_filter.1 (mem_coe.1 hv)).1)
    have h3 : N.card ≤ Rz.card := h.near
    have h4 := card_le_card h1
    have h5 := card_union_le (D₁ ∪ Tr ∪ D₀.filter fun v => μ v ∈ Tr) N
    have h6 := card_union_le (D₁ ∪ Tr) (D₀.filter fun v => μ v ∈ Tr)
    have h7 := card_union_le D₁ Tr
    omega
  -- majority class
  obtain ⟨o, D, hD, ho⟩ : ∃ (o : Bool) (D : Finset (Fin (m+1))), (∀ v, v ∈ D ↔ v ∈ D₁ ∧ col v = o) ∧ D₁.card ≤ 2*D.card := by
    have key (o : Bool) : ∃ D : Finset (Fin (m+1)), ∀ v, v ∈ D ↔ v ∈ D₁ ∧ col v = o := ⟨D₁.filter fun v => col v = o, fun v => mem_filter⟩
    obtain ⟨A₁, hA₁⟩ := key true
    obtain ⟨A₂, hA₂⟩ := key false
    have h1 : D₁.card ≤ A₁.card + A₂.card := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      cases h2 : col v
      · exact mem_union_right _ ((hA₂ v).2 ⟨hv, h2⟩)
      · exact mem_union_left _ ((hA₁ v).2 ⟨hv, h2⟩)
    by_cases h2 : D₁.card ≤ 2*A₁.card
    · exact ⟨true, A₁, hA₁, h2⟩
    · exact ⟨false, A₂, hA₂, by omega⟩
  refine ⟨fun v => decide (col v = o), D, fun v hv => (mem_filter.1 ((hD v).1 hv).1).1,
    fun x y ha he => hcol x y ha ?_, fun v hv => ?_, by omega⟩
  · have he : decide (col x = o) = decide (col y = o) := he
    cases h1 : col x <;> cases h2 : col y <;> cases o <;> simp_all
  · obtain ⟨h1, h2⟩ := (hD v).1 hv
    obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 h1
    obtain ⟨g1, g2, g3⟩ := dx v h3
    obtain ⟨g4, g5⟩ := nt g1 h4
    obtain ⟨g6, g7⟩ := nt g2 h5
    refine ⟨g4, g5, g6, g7, decide_eq_true h2, decide_eq_false fun h7 => hcol _ _ g3 (h2.trans h7.symm), fun u hu ha => h6 ?_⟩
    exact mem_filter.2 ⟨mem_univ _, (mem_blk.1 g4).2.1, u, hu, ha⟩

end Frame

/-- The bulk. -/
def slab (E : Env m H) (X Rz O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) (cl : Fin (m+1) → Bool)
    (D : Finset (Fin (m+1))) (μ : Fin (m+1) → Fin (m+1)) (T : Tilt n) (s b l J₁ : ℕ) :
    Slab m n {k // k ∈ (Blk E X Rz O rep).image rep} where
  Z k := (Blk E X Rz O rep).filter fun v => rep v = k.1
  cl := cl
  D := D
  μ := μ
  T := T
  s := s
  b := b
  l := l
  J₁ := J₁

namespace Frame
variable {E : Env m H} {X Rz O : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} {A : ℕ} {cl : Fin (m+1) → Bool}
  {D : Finset (Fin (m+1))} {μ : Fin (m+1) → Fin (m+1)} {T : Tilt n} {s b l J₁ : ℕ}

theorem mem_Z {k : {k // k ∈ (Blk E X Rz O rep).image rep}} {v : Fin (m+1)} :
    v ∈ (slab E X Rz O rep cl D μ T s b l J₁).Z k ↔ v ∈ Blk E X Rz O rep ∧ rep v = k.1 := mem_filter

/-- Sums over the bulk. -/
theorem sum_Z {α : Type} [AddCommMonoid α] (g : Fin (m+1) → α) :
    ∑ k, ∑ v ∈ (slab E X Rz O rep cl D μ T s b l J₁).Z k, g v = ∑ v ∈ Blk E X Rz O rep, g v := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=Blk E X Rz O rep) (t:=(Blk E X Rz O rep).image rep) (g:=rep)
    (fun v hv => mem_image_of_mem _ hv) g)
  exact sum_coe_sort ((Blk E X Rz O rep).image rep) fun k => ∑ v ∈ (Blk E X Rz O rep).filter (fun v => rep v = k), g v

theorem card_Z (Q : Fin (m+1) → Prop) {dQ : DecidablePred Q} : ∑ k, (((slab E X Rz O rep cl D μ T s b l J₁).Z k).filter Q).card =
    ((Blk E X Rz O rep).filter Q).card := by
  have h1 := sum_Z (E:=E) (X:=X) (Rz:=Rz) (O:=O) (rep:=rep) (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)
    fun v => if Q v then 1 else 0
  simp only [← sum_filter, sum_const, smul_eq_mul, mul_one] at h1
  exact h1

variable (h : Frame E X Rz O rep L A)
include h

theorem kx : Fintype.card {k // k ∈ (Blk E X Rz O rep).image rep} ≤ m := by
  rw [Fintype.card_coe]
  have h1 : ((Blk E X Rz O rep).image rep).card ≤ _ := card_image_le
  have h2 := h.c1
  have h3 := card_pos.2 h.xne
  omega

theorem pi_sum : ∑ k, ((slab E X Rz O rep cl D μ T s b l J₁).Z k ∩ E.PI).card = E.Λ.card := by
  have h1 := card_Z (E:=E) (X:=X) (Rz:=Rz) (O:=O) (rep:=rep) (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)
    (fun v => v ∈ E.PI) (dQ:=fun v => inferInstance)
  simp only [filter_mem_eq_inter] at h1
  rw [h1, inter_eq_right.2 fun u hu => h.pi_blk hu, h.pi_card]

theorem no_sum : ∑ k, (((slab E X Rz O rep cl D μ T s b l J₁).Z k).filter fun v => v ∉ E.PI).card + E.Λ.card =
    (Blk E X Rz O rep).card := by
  rw [card_Z, ← h.pi_card, ← filter_card_add_filter_neg_card_eq_card (s:=Blk E X Rz O rep) fun v => v ∈ E.PI, filter_mem_eq_inter,
    inter_eq_right.2 fun u hu => h.pi_blk hu, Nat.add_comm]

/-- Contacts of hubs avoid the partners of tilted vertices. -/
theorem nl_sum (hD : ∀ v ∈ D, μ v ∈ Blk E X Rz O rep ∧ μ v ∉ E.PI ∧ ∀ y ∈ X, ¬ E.G.Adj (μ v) y)
    (inj : Set.InjOn μ (D : Set (Fin (m+1)))) :
    ∑ j, ∑ k, (((slab E X Rz O rep cl D μ T s b l J₁).Z k).filter fun v => v ∉ E.PI ∧ E.ct v = some j).card + E.Λ.card + D.card ≤
      (Blk E X Rz O rep).card := by
  simp only [card_Z]
  have h1 : ∑ j, ((Blk E X Rz O rep).filter fun v => v ∉ E.PI ∧ E.ct v = some j).card ≤
      (Blk E X Rz O rep \ (E.PI ∪ D.image μ)).card := by
    rw [← card_biUnion fun i _ j _ hij => disjoint_left.2 fun v h1 h2 => hij
      (Option.some.inj ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2))]
    refine card_le_card fun v hv => ?_
    obtain ⟨j, _, h2⟩ := mem_biUnion.1 hv
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h2
    refine mem_sdiff.2 ⟨h3, fun h6 => (mem_union.1 h6).elim h4 fun h7 => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h7
    obtain ⟨y, hy, ha, _⟩ := h.ctj _ h4 j h5
    exact (hD u hu).2.2 y hy ha
  have h2 : (E.PI ∪ D.image μ).card = E.Λ.card + D.card := by
    rw [card_union_of_disjoint (disjoint_left.2 fun v h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h2; exact (hD u hu).2.1 h1), h.pi_card, card_image_of_injOn inj]
  have h3 : E.PI ∪ D.image μ ⊆ Blk E X Rz O rep := union_subset (fun u hu => h.pi_blk hu) fun v hv => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv; exact (hD u hu).1
  have h4 := card_sdiff_add_card_eq_card h3
  omega

theorem int_sum : ∑ k, (internal E.G ((slab E X Rz O rep cl D μ T s b l J₁).Z k)).card = (internal E.G (Blk E X Rz O rep)).card := by
  rw [← card_biUnion fun k _ k' _ hk => disjoint_left.2 fun a ha ha' => ?_]
  · congr 1
    ext a
    rw [mem_biUnion]
    induction a using Sym2.inductionOn with
    | _ i j =>
      constructor
      · rintro ⟨k, _, h1⟩
        obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 h1
        exact Fam.mem_internal.2 ⟨h1, (mem_Z.1 h2).1, (mem_Z.1 h3).1⟩
      · intro h1
        obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 h1
        exact ⟨⟨rep i, mem_image_of_mem _ h2⟩, mem_univ _, Fam.mem_internal.2 ⟨h1, mem_Z.2 ⟨h2, rfl⟩, mem_Z.2 ⟨h3, (h.same h2 h3 h1).symm⟩⟩⟩
  · induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨_, h2, _⟩ := Fam.mem_internal.1 ha
      obtain ⟨_, h2', _⟩ := Fam.mem_internal.1 ha'
      exact hk (Subtype.ext ((mem_Z.1 h2).2.symm.trans (mem_Z.1 h2').2))

/-- Edges of the bulk. -/
theorem mo_sum : (slab E X Rz O rep cl D μ T s b l J₁).Mo E + (slab E X Rz O rep cl D μ T s b l J₁).Nc E + E.Λ.card ≤ m ∧
    m ≤ (slab E X Rz O rep cl D μ T s b l J₁).Mo E + (slab E X Rz O rep cl D μ T s b l J₁).Nc E + E.Λ.card + X.card +
      2*(Rz.card + (Omt X O rep).card) := by
  have h1 : (slab E X Rz O rep cl D μ T s b l J₁).Mo E + (slab E X Rz O rep cl D μ T s b l J₁).Nc E =
      (internal E.G (Blk E X Rz O rep)).card + ∑ v ∈ Blk E X Rz O rep, (E.nbs v).card := by
    unfold Slab.Mo Slab.Nc
    rw [sum_add_distrib, h.int_sum, add_assoc, ← sum_add_distrib, ← sum_Z (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [add_comm]
    exact sum_inter_add_sum_diff _ _ _
  rw [h1]
  exact h.edges

theorem nc_le : (slab E X Rz O rep cl D μ T s b l J₁).Nc E ≤ E.Λ.card := by
  rw [← h.pi_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)]
  unfold Slab.Nc
  refine sum_le_sum fun k _ => ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun v hv => h.nbs_le (mem_Z.1 (mem_inter.1 hv).1).1

theorem pi_nbs (hd : E.C.dep = true) {v : Fin (m+1)} (hv : v ∈ E.PI) : (∀ y ∈ E.nbs v, (E.f₀ y).val = 0) ∧ (E.nbs v).card = 1 := by
  obtain ⟨y, hy, h1, h2⟩ := h.dep0 hd v hv
  have h3 := h.nbs_le (h.pi_blk hv)
  have h4 : y ∈ E.nbs v := mem_filter.2 ⟨h.xy hy, h1⟩
  refine ⟨fun y' hy' => ?_, le_antisymm h3 (card_pos.2 ⟨y, h4⟩)⟩
  rw [card_le_one.1 h3 y' hy' y h4]; exact h2

theorem nc_eq (hd : E.C.dep = true) : (slab E X Rz O rep cl D μ T s b l J₁).Nc E = E.Λ.card := by
  rw [← h.pi_sum (cl:=cl) (D:=D) (μ:=μ) (T:=T) (s:=s) (b:=b) (l:=l) (J₁:=J₁)]
  unfold Slab.Nc
  refine sum_congr rfl fun k _ => ?_
  rw [card_eq_sum_ones]
  exact sum_congr rfl fun v hv => (h.pi_nbs hd (mem_inter.1 hv).2).2

/-- **The bulk is good.** -/
theorem good {w J₀ s₀ : ℕ} {e : ℝ} {ε₁ ε₂ : ℕ → ℝ} (hcl : ∀ x y, E.G.Adj x y → cl x ≠ cl y)
    (hD : ∀ v ∈ D, v ∈ Blk E X Rz O rep ∧ v ∉ E.PI ∧ μ v ∈ Blk E X Rz O rep ∧ μ v ∉ E.PI ∧ cl v = true ∧ cl (μ v) = false ∧ E.G.Adj v (μ v))
    (inj : Set.InjOn μ (D : Set (Fin (m+1)))) (hw : 0 < w) (hn : m + 2 = n + w) (sl₁ : Slope T ε₁ e) (sl₂ : Slope T.partner ε₂ e)
    (he : e ≤ 1/100) (l0 : 0 < l) (c₁ : J₀ + A + s₀ + w + 3 ≤ J₁) (c₂ : J₁ + 2*A + 4*w + 20 ≤ b) (c₃ : 4*b ≤ n) (c₄ : s₀ + w ≤ s) :
    (slab E X Rz O rep cl D μ T s b l J₁).Good E w L A J₀ s₀ e ε₁ ε₂ where
  hw := hw
  hn := hn
  sub k v hv := mem_compl.2 (mem_blk.1 (mem_Z.1 hv).1).2.2.1
  out k := disjoint_left.2 fun v hv hy => by
    obtain ⟨h1, h2, _⟩ := mem_blk.1 (mem_Z.1 hv).1
    exact h2 (h.yz v hy h1).1
  sep k k' hk := ⟨disjoint_left.2 fun v h1 h2 => hk (Subtype.ext ((mem_Z.1 h1).2.symm.trans (mem_Z.1 h2).2)), fun u hu v hv ha =>
    hk (Subtype.ext ((mem_Z.1 hu).2.symm.trans ((h.same (mem_Z.1 hu).1 (mem_Z.1 hv).1 ha).trans (mem_Z.1 hv).2)))⟩
  size k := (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_blk.1 (mem_Z.1 hv).1).1, (mem_Z.1 hv).2⟩).trans (h.cut.size k.1)
  bip k u _ v _ ha := hcl u v ha
  indep k u hu v hv := h.ind u (mem_inter.1 hu).2 v (mem_inter.1 hv).2
  one k v hv y hy y' hy' ha ha' := card_le_one.1 (h.nbs_le (mem_Z.1 hv).1) y (mem_filter.2 ⟨hy, ha⟩) y' (mem_filter.2 ⟨hy', ha'⟩)
  ct k v hv y hy ha := h.xA y (h.nb (mem_Z.1 hv).1 hy ha)
  gap k v hv y hy ha hc := h.gap v (mem_Z.1 hv).1 y (h.nb (mem_Z.1 hv).1 hy ha) ha hc
  tD v hv := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hD v hv
    refine ⟨h5, h2, fun h8 => ?_, h6, h4, fun k => ?_⟩
    · have := (hD _ h8).2.2.2.2.1
      rw [show cl (μ v) = true from this] at h6; cases h6
    · rw [mem_Z, mem_Z, h.same h1 h3 h7]
      exact ⟨fun h8 => ⟨h3, h8.2⟩, fun h8 => ⟨h1, h8.2⟩⟩
  inj := inj
  sl₁ := sl₁
  sl₂ := sl₂
  he := he
  l0 := l0
  c₁ := c₁
  c₂ := c₂
  c₃ := c₃
  c₄ := c₄

end Frame
end LargeTrees.Place
