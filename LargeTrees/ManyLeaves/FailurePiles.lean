import LargeTrees.ManyLeaves.TwoPilesParams

/-!
# Linear piles on a sequence of failures

What the max-degree cases (a), (b) and (c, two linear piles) of `degree.tex` give on a sequence of
failures. With `o(n)` leaf parents at most one pile is linear (`failures_one_linear_pile`), and if a
pile is linear then so is the number of leaves outside it (`failures_linear_outside`).
The remaining case, one linear pile and all others `o(n)`, is not excluded here.
-/

open Finset Filter Topology
open scoped Classical

namespace LargeTrees.ManyLeaves

/-- Two different vertices cannot both carry `βn` leaves. -/
theorem failures_one_linear_pile {S : TreeSeq} (hF : Failures S)
    (hk : Tendsto (fun j => ((leafParents (S.G j)).card : ℝ) / S.N j) atTop (𝓝 0))
    {β : ℝ} (hβ : 0 < β) : ∀ᶠ j in atTop, ∀ u v : Fin (S.N j),
      β * S.N j ≤ pile (S.G j) u → β * S.N j ≤ pile (S.G j) v → u = v := by
  obtain ⟨η, hη, n₀, h⟩ := graceful_of_two_piles hβ
  filter_upwards [hF.2.eventually_ge_atTop (n₀ + 1), hk.eventually (gt_mem_nhds hη)]
    with j hj hkj u v hu hv
  by_contra huv
  have hn : (0 : ℝ) < S.N j := by exact_mod_cast (by omega : 0 < S.N j)
  exact (hF.1 j).2 (h _ (by omega) _ (hF.1 j).1 u v huv hu hv ((div_lt_iff₀ hn).1 hkj).le)

/-- A linear pile leaves linearly many leaves outside. No hypothesis on the leaf parents. -/
theorem failures_linear_outside {S : TreeSeq} (hF : Failures S) {α : ℝ} (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ u : Fin (S.N j), α * S.N j ≤ pile (S.G j) u →
      pile (S.G j) u + η * S.N j < leafCount (S.G j) := by
  obtain ⟨η, hη, n₀, h⟩ := graceful_of_few_outside hα
  refine ⟨η, hη, ?_⟩
  filter_upwards [hF.2.eventually_ge_atTop n₀] with j hj u hu
  by_contra hlt
  exact (hF.1 j).2 (h _ hj _ (hF.1 j).1 u (univ.filter fun y => (S.G j).Adj u y ∧ (S.G j).degree y = 1)
    (fun v hv => (mem_filter.1 hv).2) hu (not_lt.1 hlt))

end LargeTrees.ManyLeaves
