import LargeTrees.LongChains.Tree.SkeletonBalls

/-! Leaf stripping of the skeleton. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}

/-- Vertices of `T` with at least two skeleton neighbours in `T`. -/
def strip (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Finset (Fin n) := T.filter fun v => 2 ≤ (nbs G v ∩ T).card

/-- No proper nonempty part of `T` is closed under skeleton neighbours in `T`. -/
def Linked (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ A ⊆ T, A.Nonempty → (∀ v ∈ A, ∀ u ∈ T, u ∈ nbs G v → u ∈ A) → A = T

private lemma path_run {b u : Fin n} (p : G.Walk b u) :
    ∀ a : Fin n, p.IsPath → a ∉ p.support → G.Adj a b → G.degree u ≠ 2 →
      ∃ (x : Fin n) (q : G.Walk x u), q.IsPath ∧ Run G a b x ∧ q.length ≤ p.length := by
  induction p with
  | nil =>
    intro a _ _ _ hu
    exact ⟨_, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Run.here (a := a) hu, le_rfl⟩
  | @cons b c u hbc p' ih =>
    intro a hp ha hab hu
    by_cases hb : G.degree b = 2
    · rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ha
      have hca : c ≠ a := fun h => ha.2 (h ▸ SimpleGraph.Walk.start_mem_support p')
      obtain ⟨x, q, hq, hrun, hlen⟩ := ih b hp.1 hp.2 hbc hu
      refine ⟨x, q, hq, Run.next hb hbc hca hrun, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      exact hlen.trans (Nat.le_succ _)
    · exact ⟨b, SimpleGraph.Walk.cons hbc p', hp, Run.here (a := a) hb, le_rfl⟩

theorem linked_skel (hG : G.IsTree) : Linked G (skel G) := by
  intro A hAsub hAne hclosed
  refine Subset.antisymm hAsub ?_
  intro u hu
  have hu_deg : G.degree u ≠ 2 := (mem_filter.1 hu).2
  have aux : ∀ k : ℕ, ∀ v : Fin n, ∀ p : G.Walk v u, p.IsPath → p.length ≤ k → v ∈ A → u ∈ A := by
    intro k
    induction k with
    | zero =>
      intro v p _ hlen hvA
      have hvu : v = u := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hvu
      exact hvA
    | succ k ih =>
      intro v p hp hlen hvA
      by_cases hvu : v = u
      · subst hvu
        exact hvA
      · obtain ⟨b, hvb, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvu p
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        obtain ⟨x, q, hq, hrun, hqlen⟩ := path_run p' v hp.1 hp.2 hvb hu_deg
        have hx_nbs : x ∈ nbs G v := mem_nbs.2 ⟨b, hvb, hrun⟩
        have hx_skel : x ∈ skel G := mem_filter.2 ⟨mem_univ _, hrun.stop⟩
        have hxA : x ∈ A := hclosed v hvA x hx_skel hx_nbs
        rw [SimpleGraph.Walk.length_cons] at hlen
        exact ih x q hq (by omega) hxA
  obtain ⟨v, hv⟩ := hAne
  obtain ⟨p, hp⟩ := hG.isConnected.exists_isPath v u
  exact aux p.length v p hp le_rfl hv

theorem Linked.strip (hT : T ⊆ skel G) (h : Linked G T) : Linked G (strip G T) := by
  intro A hAsub hAne hclosed
  let A' : Finset (Fin n) := A ∪ (T \ LargeTrees.LongChains.strip G T).filter fun v => ∃ a ∈ A, a ∈ nbs G v
  have hA'sub : A' ⊆ T := by
    intro x hx
    dsimp only [A'] at hx
    rcases mem_union.1 hx with hxA | hxF
    · exact (mem_filter.1 (hAsub hxA)).1
    · exact (mem_sdiff.1 (mem_filter.1 hxF).1).1
  have hA'ne : A'.Nonempty := by
    dsimp only [A']
    exact hAne.mono subset_union_left
  have hA'closed : ∀ v ∈ A', ∀ u ∈ T, u ∈ nbs G v → u ∈ A' := by
    intro v hv u huT huv
    dsimp only [A'] at hv ⊢
    rcases mem_union.1 hv with hvA | hvF
    · by_cases huS : u ∈ LargeTrees.LongChains.strip G T
      · exact mem_union_left _ (hclosed v hvA u huS huv)
      · have hvT : v ∈ T := (mem_filter.1 (hAsub hvA)).1
        have hv_deg : G.degree v ≠ 2 := (mem_filter.1 (hT hvT)).2
        exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨huT, huS⟩, v, hvA, nbs_symm hv_deg huv⟩)
    · obtain ⟨hvSD, a, haA, hav⟩ := mem_filter.1 hvF
      obtain ⟨hvT, hvS⟩ := mem_sdiff.1 hvSD
      have hcard : (nbs G v ∩ T).card ≤ 1 := by
        by_contra hle
        exact hvS (mem_filter.2 ⟨hvT, by omega⟩)
      have haT : a ∈ T := (mem_filter.1 (hAsub haA)).1
      have hua : u = a := card_le_one.1 hcard u (mem_inter.2 ⟨huv, huT⟩) a (mem_inter.2 ⟨hav, haT⟩)
      exact mem_union_left _ (by rw [hua]; exact haA)
  have hA'eq : A' = T := h A' hA'sub hA'ne hA'closed
  refine Subset.antisymm hAsub ?_
  intro x hxS
  have hxT : x ∈ T := (mem_filter.1 hxS).1
  have hxA' : x ∈ A' := by rw [hA'eq]; exact hxT
  dsimp only [A'] at hxA'
  rcases mem_union.1 hxA' with hxA | hxF
  · exact hxA
  · exact absurd hxS (mem_sdiff.1 (mem_filter.1 hxF).1).2

theorem Linked.cover (hT : T ⊆ skel G) (h : Linked G T) (h3 : 3 ≤ T.card) : T ⊆ grow G (LargeTrees.LongChains.strip G T) := by
  intro v hvT
  by_cases hvS : v ∈ LargeTrees.LongChains.strip G T
  · unfold grow
    exact mem_union_left _ hvS
  · have hcardv : (nbs G v ∩ T).card ≤ 1 := by
      by_contra hle
      exact hvS (mem_filter.2 ⟨hvT, by omega⟩)
    rcases (nbs G v ∩ T).eq_empty_or_nonempty with hemp | hne
    · have hsing : ({v} : Finset (Fin n)) = T := by
        refine h {v} (singleton_subset_iff.2 hvT) (singleton_nonempty v) fun x hx y hyT hxy => ?_
        rw [mem_singleton] at hx
        rw [hx] at hxy
        have hmem : y ∈ nbs G v ∩ T := mem_inter.2 ⟨hxy, hyT⟩
        rw [hemp] at hmem
        exact absurd hmem (not_mem_empty y)
      rw [← hsing, card_singleton] at h3
      omega
    · obtain ⟨u, huI⟩ := hne
      obtain ⟨huv, huT⟩ := mem_inter.1 huI
      by_cases huS : u ∈ LargeTrees.LongChains.strip G T
      · unfold grow
        exact mem_union_right _ (mem_biUnion.2 ⟨u, huS, nbs_symm (mem_filter.1 (hT hvT)).2 huv⟩)
      · have hcardu : (nbs G u ∩ T).card ≤ 1 := by
          by_contra hle
          exact huS (mem_filter.2 ⟨huT, by omega⟩)
        have hvu : v ∈ nbs G u := nbs_symm (mem_filter.1 (hT hvT)).2 huv
        have hpair : ({u, v} : Finset (Fin n)) = T := by
          refine h {u, v} (insert_subset_iff.2 ⟨huT, singleton_subset_iff.2 hvT⟩)
            (insert_nonempty u {v}) fun x hx y hyT hxy => ?_
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with hx_u | hx_v
          · rw [hx_u] at hxy
            have hy : y = v :=
              card_le_one.1 hcardu y (mem_inter.2 ⟨hxy, hyT⟩) v (mem_inter.2 ⟨hvu, hvT⟩)
            simp only [hy, mem_insert, mem_singleton, or_true]
          · rw [hx_v] at hxy
            have hy : y = u :=
              card_le_one.1 hcardv y (mem_inter.2 ⟨hxy, hyT⟩) u (mem_inter.2 ⟨huv, huT⟩)
            simp only [hy, mem_insert, true_or]
        have hle2 : T.card ≤ 2 := by
          rw [← hpair]
          exact card_le_two
        omega

end LargeTrees.LongChains
