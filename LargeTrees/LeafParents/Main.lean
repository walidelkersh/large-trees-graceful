import LargeTrees.LeafParents.HubStarts
import LargeTrees.LeafParents.PeriodicStarts

/-!
# Trees with many leaf parents

`parents`: for every `ε > 0`, all sufficiently large trees with at least `ε m` leaf parents are graceful
(Theorem `parenttheorem` of the paper).
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Struct Filter
open scoped Classical

variable {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))}

theorem parents_seq (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (ht : ∀ j, (G j).IsTree) (hM : ∀ j, j + 2 ≤ M j) {ε : ℝ} (ε0 : 0 < ε)
    (hLP : ∀ j, ε*M j ≤ (LP (G j)).card) : ∃ j, Graceful (G j) := by
  obtain ⟨HD, few, ui⟩ := exists_hd h𝒰 ht fun j => by have := hM j; omega
  have lim (K : ℕ) : ∀ᶠ j in 𝒰, K ≤ M j := by
    filter_upwards [h𝒰 (eventually_ge_atTop K)] with j hj; have := hM j; omega
  have h : Tame 𝒰 M G HD := ⟨ht, fun j => by have := hM j; omega, lim, few, ui⟩
  by_cases hα : ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in 𝒰, ∃ z, η*M j ≤ (((LP (G j)).filter fun v => (G j).Adj v z).card : ℝ)
  · -- one vertex with many leaf parents around it
    obtain ⟨η, η0, h1⟩ := hα
    have h2 (j) : ∃ z, (∃ z, η*M j ≤ (((LP (G j)).filter fun v => (G j).Adj v z).card : ℝ)) →
        η*M j ≤ (((LP (G j)).filter fun v => (G j).Adj v z).card : ℝ) := by
      by_cases h : ∃ z, η*M j ≤ (((LP (G j)).filter fun v => (G j).Adj v z).card : ℝ)
      · obtain ⟨z, hz⟩ := h; exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose zz hzz using h2
    have few' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((insert (zz j) (HD j)).card : ℝ) ≤ ε*M j := fun ε hε => by
      filter_upwards [few (ε/2) (by positivity), h.big (2/ε)] with j a1 a2
      have a3 : ((insert (zz j) (HD j)).card : ℝ) ≤ (HD j).card + 1 := by exact_mod_cast card_insert_le _ _
      rw [div_le_iff₀ hε] at a2
      linarith only [a1, a2, a3]
    have h' : Tame 𝒰 M G fun j => insert (zz j) (HD j) := by
      refine ⟨ht, h.pos, lim, few', fun ε hε => ?_⟩
      obtain ⟨D, hD⟩ := ui ε hε
      refine ⟨D, hD.mono fun j hj => le_trans (Nat.cast_le.2 (sum_le_sum_of_subset fun v hv => ?_)) hj⟩
      obtain ⟨_, a1, a2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨mem_univ _, fun a3 => a1 (mem_insert_of_mem a3), a2⟩
    obtain ⟨C, hC⟩ : ∃ C : ∀ j, Finset (Fin (M j+1)), C = fun j => ((LP (G j)).filter fun v => (G j).Adj v (zz j)) \ insert (zz j) (HD j) := ⟨_, rfl⟩
    have Cs {j v} (hv : v ∈ C j) : v ∈ LP (G j) ∧ (G j).Adj v (zz j) ∧ v ∉ insert (zz j) (HD j) := by
      rw [hC] at hv
      obtain ⟨a1, a2⟩ := mem_sdiff.1 hv
      exact ⟨(mem_filter.1 a1).1, (mem_filter.1 a1).2, a2⟩
    have CK (j) : C j ⊆ Kon (G j) (insert (zz j) (HD j)) := fun v hv => by
      obtain ⟨a1, a2, a3⟩ := Cs hv
      exact mem_filter.2 ⟨mem_univ _, a3, ⟨zz j, mem_insert_self _ _, a2⟩, lp_deg (ht j) (by have := hM j; omega) a1⟩
    have Cc : ∀ᶠ j in 𝒰, η/2*M j ≤ (C j).card := by
      filter_upwards [h1, few' (η/2) (by positivity)] with j a1 a2
      have a3 := hzz j a1
      have a4 : (((LP (G j)).filter fun v => (G j).Adj v (zz j)).card : ℝ) ≤ (C j).card + (insert (zz j) (HD j)).card := by
        rw [hC]; exact_mod_cast card_le_card_sdiff_add_card
      linarith only [a2, a3, a4]
    exact core h' (Pool:=C) (ε:=η/2) (by positivity) (fun j v hv => (Cs hv).1) Cc (dep:=true) (zz:=zz) (fun _ j v hv => (Cs hv).2.1)
      (fun h => absurd h (by simp)) (tilts_kon h' CK (by positivity) Cc)
      (provider_one h' CK (by positivity) Cc fun _ j => ⟨mem_insert_self _ _, fun v hv => (Cs hv).2.1⟩)
  -- leaf parents spread out
  have hι : ∀ ι : ℝ, 0 < ι → ∀ᶠ j in 𝒰, ∀ y, (((LP (G j)).filter fun v => (G j).Adj v y).card : ℝ) ≤ ι*M j := fun ι hι => by
    refine (Ultrafilter.eventually_not.2 fun h1 => hα ⟨ι, hι, h1⟩).mono fun j hj y => ?_
    exact (not_le.1 fun h1 => hj ⟨y, h1⟩).le
  by_cases hβ : ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in 𝒰, η*M j ≤ ((Kon (G j) (HD j)).card : ℝ)
  · obtain ⟨η, η0, h1⟩ := hβ
    exact core h ε0 (fun j => Subset.rfl) (.of_forall hLP) (dep:=false) (zz:=fun _ => 0) (fun h => absurd h (by simp)) (fun _ => hι)
      (tilts_kon h (fun j => Subset.rfl) η0 h1) (provider_one h (fun j => Subset.rfl) η0 h1 fun h => absurd h (by simp))
  · have hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((Kon (G j) (HD j)).card : ℝ) ≤ ε*M j := fun ε hε =>
      (Ultrafilter.eventually_not.2 fun h1 => hβ ⟨ε, hε, h1⟩).mono fun j hj => (not_le.1 hj).le
    exact core h ε0 (fun j => Subset.rfl) (.of_forall hLP) (dep:=false) (zz:=fun _ => 0) (fun h => absurd h (by simp)) (fun _ => hι)
      (tilts_leaf h hK ε0 (.of_forall hLP)) (provider_two h hK ε0 (.of_forall hLP) _)

/-- **Trees with linearly many leaf parents are graceful.** -/
theorem parents {ε : ℝ} (ε0 : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ G : SimpleGraph (Fin (m+1)), G.IsTree → ε*m ≤ (LP G).card → Graceful G := by
  refine Classical.byContradiction fun hne => ?_
  have h1 (j : ℕ) : ∃ m, j + 2 ≤ m ∧ ∃ G : SimpleGraph (Fin (m+1)), G.IsTree ∧ ε*m ≤ (LP G).card ∧ ¬ Graceful G := by
    refine Classical.byContradiction fun h => hne ⟨j+2, fun m hm G h1 h2 => ?_⟩
    exact Classical.byContradiction fun h3 => h ⟨m, hm, G, h1, h2, h3⟩
  choose M hM G ht hLP hG using h1
  obtain ⟨j, hj⟩ := parents_seq (𝒰:=hyperfilter ℕ) Nat.hyperfilter_le_atTop ht hM ε0 hLP
  exact hG j hj

end LargeTrees.Place
