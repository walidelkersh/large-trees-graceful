import LargeTrees

/-- info: 'LargeTrees.large_trees_graceful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LargeTrees.large_trees_graceful

example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → LargeTrees.Graceful G :=
  LargeTrees.large_trees_graceful
