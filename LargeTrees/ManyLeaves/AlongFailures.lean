import LargeTrees.LeafParents.Main
import LargeTrees.ManyLeaves.Prepare
import LargeTrees.Place.Medium.Main

/-! Class 2: the proved "for all large trees" theorems, read along a sequence of failures. -/

open Finset Filter Topology
open scoped Classical

namespace LargeTrees.ManyLeaves

/-- The two names for the set of leaf parents agree. -/
theorem LP_eq_leafParents {m : ℕ} (G : SimpleGraph (Fin (m+1))) : LargeTrees.Struct.LP G = leafParents G := by
  ext v
  constructor <;>
  · intro hv
    simp only [LargeTrees.Struct.LP, leafParents, mem_filter, mem_univ, true_and] at hv ⊢
    convert hv

/-- The leaves counted at `v` in `medium_piles` are the pile at `v`. -/
theorem lat_card {m : ℕ} (G : SimpleGraph (Fin (m+1))) (v : Fin (m+1)) : (LargeTrees.Place.lat G v).card = pile G v := by
  unfold pile
  congr 1
  ext l
  simp only [LargeTrees.Place.mem_lat, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (LargeTrees.Place.lp_spec h1).1
    rw [h2] at h3
    refine ⟨h3.symm, ?_⟩
    convert h1
  · rintro ⟨h1, h2⟩
    exact ⟨by convert h2, ((LargeTrees.Place.lp_spec (by convert h2)).2 v h1.symm).symm⟩

/-- The piles add up to the number of leaves. -/
theorem sum_pile {n : ℕ} (G : SimpleGraph (Fin n)) : ∑ v, pile G v = leafCount G := by
  unfold pile leafCount
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : G.degree y = 1
  · have hy : (∑ v : Fin n, if G.Adj v y then 1 else 0) = 1 := by
      rw [← card_filter]
      have hdeg : (G.neighborFinset y).card = 1 := by rw [G.card_neighborFinset_eq_degree]; exact h
      rw [← hdeg]
      congr 1
      ext v
      simp [G.adj_comm]
    refine Eq.trans (b := 1) ?_ ?_
    · refine (sum_congr rfl fun v _ => ?_).trans hy
      split
      · next h1 =>
        split
        · rfl
        · next h2 => exact absurd h1.1 h2
      · next h1 =>
        split
        · next h2 => exact (h1 ⟨h2, by convert h⟩).elim
        · rfl
    · split
      · rfl
      · next h1 => exact (h1 (by convert h)).elim
  · refine Eq.trans (b := 0) ?_ ?_
    · refine sum_eq_zero fun v _ => ?_
      split
      · next h1 => exact (h (by convert h1.2)).elim
      · rfl
    · split
      · next h1 => exact (h (by convert h1)).elim
      · rfl

private theorem parents_nat {ε : ℝ} (ε0 : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → ε * n ≤ (leafParents G).card → Graceful G := by
  obtain ⟨m₀, hm₀⟩ := LargeTrees.Place.parents ε0
  refine ⟨m₀ + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    change ∀ G : SimpleGraph (Fin (m + 1)), G.IsTree → ε * ((m + 1 : ℕ) : ℝ) ≤ (leafParents G).card → Graceful G
    intro G ht hLP
    refine hm₀ m (by omega) G ht ?_
    rw [LP_eq_leafParents]
    have hle : (m : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_le.2 (Nat.le_succ m)
    exact (mul_le_mul_of_nonneg_left hle ε0.le).trans hLP

/-- Failures have `o(N)` leaf parents (from `LargeTrees.Place.parents`). -/
theorem failures_few_parents {S : TreeSeq} (hF : Failures S) :
    Tendsto (fun j => ((leafParents (S.G j)).card : ℝ) / S.N j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := parents_nat hε
  filter_upwards [hF.2.eventually_ge_atTop (n₀ + 1)] with j hj
  have hn : (0 : ℝ) < S.N j := by exact_mod_cast (by omega : 0 < S.N j)
  have hlt : ((leafParents (S.G j)).card : ℝ) < ε * S.N j := by
    by_contra hle
    exact (hF.1 j).2 (hn₀ (S.N j) (by omega) (S.G j) (hF.1 j).1 (not_lt.1 hle))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hn).2 hlt

theorem medium_piles_nat {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree →
      η * n ≤ ((∑ v ∈ univ.filter (fun v => (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - κ)), pile G v : ℕ) : ℝ) →
      ((leafParents G).card : ℝ) ≤ δ * n → (∀ v, (pile G v : ℝ) ≤ δ * n) → Graceful G := by
  obtain ⟨δ₀, hδ₀, m₀, hm₀⟩ := LargeTrees.Place.medium_piles hκ hκ1 (lt_min hη one_pos) (min_le_right η 1)
  refine ⟨δ₀ / 2, by positivity, m₀ + 2, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    change ∀ G : SimpleGraph (Fin (m + 1)), G.IsTree →
      η * ((m + 1 : ℕ) : ℝ) ≤ ((∑ v ∈ univ.filter (fun v => (pile G v : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - κ)), pile G v : ℕ) : ℝ) →
      ((leafParents G).card : ℝ) ≤ δ₀ / 2 * ((m + 1 : ℕ) : ℝ) → (∀ v, (pile G v : ℝ) ≤ δ₀ / 2 * ((m + 1 : ℕ) : ℝ)) → Graceful G
    intro G ht hsum hLP hp
    have hm1 : 1 ≤ m := by omega
    have h2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    have hδm : δ₀ / 2 * ((m + 1 : ℕ) : ℝ) ≤ δ₀ * m := by
      have := mul_le_mul_of_nonneg_left h2m (by positivity : 0 ≤ δ₀ / 2)
      linarith
    refine hm₀ m (by omega) G ht ?_ (hLP.trans hδm) fun v => ?_
    · have hmin : min η 1 * m ≤ η * ((m + 1 : ℕ) : ℝ) := by
        have h1 : min η 1 ≤ η := min_le_left _ _
        have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_succ m)
        have h3 : 0 ≤ min η 1 := le_min hη.le zero_le_one
        exact (mul_le_mul_of_nonneg_left h2 h3).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      refine (hmin.trans hsum).trans (le_of_eq (congrArg Nat.cast ?_))
      refine sum_congr ?_ fun v _ => (lat_card G v).symm
      ext v
      simp only [mem_filter, mem_univ, true_and, lat_card]
    · rw [lat_card]
      exact (hp v).trans hδm

end LargeTrees.ManyLeaves
