import LargeTrees.Completion.ListLaw
import LargeTrees.Completion.StartLaw

/-! Akram Younso, Every sufficiently large tree is graceful, v4, Appendix D.3 §1. -/
noncomputable section
namespace LargeTrees.Completion
open Filter RandomTree.Colour
open scoped Topology

/-- The sampling law is defined by the six-tuple experiment of D.3.
The probability of a draw admitting a bad edit and pairing tends to zero. -/
theorem bare_path_completion (q : ℝ) (hq : 0 < q) (hq' : q < 1 / 10000) :
    (∀ᶠ n : ℕ in atTop, Feasible n q) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun n : ℕ => prob (poolProd n q) (fun ω => ¬ CompletionGood ρ ω))
        atTop (𝓝 0) := by
  exact ⟨eventually_feasible hq hq',
    completion_of_laws hq hq' (initialCap_pos hq) (start_law hq hq') (list_law hq hq')⟩

end LargeTrees.Completion
