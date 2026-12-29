import LargeTrees

/-- info: 'LargeTrees.large_trees_graceful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LargeTrees.large_trees_graceful

example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → LargeTrees.Graceful G :=
  LargeTrees.large_trees_graceful

/-! The theorem above does not use every lemma of the library, so all of them are checked here. -/

open Lean in
run_cmd
  let env ← getEnv
  let mut theorems := #[]
  for (name, const) in env.constants.map₁.toList do
    if let (.thmInfo _, some i) := (const, env.getModuleIdxFor? name) then
      if (`LargeTrees).isPrefixOf env.header.moduleNames[i.toNat]! then theorems := theorems.push name
  if theorems.isEmpty then throwError "no theorem found"
  let axioms := ((theorems.forM CollectAxioms.collect).run env |>.run {}).2.axioms
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "a theorem depends on {a}"
