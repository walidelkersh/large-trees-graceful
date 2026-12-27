import LargeTrees.Reduction

/-!
# The statement is not empty

There are trees of every size, some graph is graceful, and some graph with `n - 1` edges is not.
-/

open SimpleGraph LargeTrees

/-- There is a tree on `n` vertices for every `n ≥ 1`. -/
theorem trees_exist (n : ℕ) (hn : 1 ≤ n) : ∃ G : SimpleGraph (Fin n), G.IsTree := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, -, hT⟩ := (SimpleGraph.top_connected (V := Fin n)).exists_isTree_le
  exact ⟨T, hT⟩

/-- A cycle on five of six vertices: `n - 1 = 5` edges, but no graceful numbering. -/
def fiveCycle : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j => (i.val < 5 ∧ j.val < 5 ∧ (i.val + 1) % 5 = j.val)
instance : DecidableRel fiveCycle.Adj := fun i j => by unfold fiveCycle; rw [SimpleGraph.fromRel_adj]; infer_instance

theorem not_graceful : ¬ Graceful fiveCycle := by
  rintro ⟨f, hf⟩
  have even : ∀ f : Equiv.Perm (Fin 6), ¬ ∀ k ∈ Finset.Icc 1 5, ∃ i j, fiveCycle.Adj i j ∧ ((f i).val - ((f j).val : ℤ)).natAbs = k := by
    decide +kernel
  refine even f fun k hk => ?_
  obtain ⟨e, he, hk'⟩ := hf.surjOn (by simpa using hk : k ∈ Set.Icc 1 (6 - 1))
  induction e with
  | _ i j => exact ⟨i, j, by simpa using he, hk'⟩

open scoped Classical in
/-- The path on four vertices has a graceful numbering: `0, 3, 1, 2`. -/
theorem path_graceful : Graceful (SimpleGraph.pathGraph 4) := by
  have hE : ∀ e, e ∈ (SimpleGraph.pathGraph 4).edgeSet ↔ e = s(0,1) ∨ e = s(1,2) ∨ e = s(2,3) := by
    intro e
    induction e with
    | _ i j => rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; revert i j; decide
  refine ⟨⟨![0,3,1,2], ![0,2,3,1], by decide, by decide⟩, ?_⟩
  rw [SimpleGraph.coe_edgeFinset]
  refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun k hk => ?_⟩
  · rcases (hE e).1 he with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rcases (hE e).1 he with rfl | rfl | rfl <;> rcases (hE e').1 he' with rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · have : k = 3 ∨ k = 2 ∨ k = 1 := by have := hk.1; have := hk.2; omega
    rcases this with rfl | rfl | rfl
    · exact ⟨s(0,1), (hE _).2 (by simp), by decide⟩
    · exact ⟨s(1,2), (hE _).2 (by simp), by decide⟩
    · exact ⟨s(2,3), (hE _).2 (by simp), by decide⟩
