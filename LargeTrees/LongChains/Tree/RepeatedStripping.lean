import LargeTrees.LongChains.Tree.LeafStripping

/-! Repeated leaf stripping keeps a positive share of the skeleton. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset Filter
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem strip_subset (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : strip G T ⊆ T := by
  unfold LargeTrees.LongChains.strip
  exact filter_subset _ T

theorem strip_iter (hG : G.IsTree) (r : ℕ) : (strip G)^[r] (skel G) ⊆ skel G ∧ Linked G ((strip G)^[r] (skel G)) := by
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact ⟨Finset.Subset.rfl, linked_skel hG⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨Finset.Subset.trans (strip_subset G _) ih.1, Linked.strip ih.1 ih.2⟩

theorem strip_many {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (h : UnifInt S fun _ => ∅) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * m (S.G j) ≤ (((strip (S.G j))^[r] (skel (S.G j))).card : ℝ) := by
  induction r with
  | zero =>
    refine ⟨1, zero_lt_one, Eventually.of_forall fun j => ?_⟩
    rw [Function.iterate_zero_apply, one_mul]
    have hle : m (S.G j) ≤ (skel (S.G j)).card := by unfold m; omega
    exact Nat.cast_le.2 hle
  | succ r ih =>
    obtain ⟨c, hc, hih⟩ := ih
    obtain ⟨δ, hδ, hball⟩ := ball_small h 1 (c / 2) (half_pos hc)
    obtain ⟨K, hK⟩ := exists_nat_ge (3 / c)
    rw [div_le_iff₀ hc, mul_comm (K : ℝ) c] at hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hih, hball, hg.1.eventually_ge_atTop 1, hg.1.eventually_ge_atTop K] with
      j hj_ih hj_ball hm1 hmK
    let T : Finset (Fin (S.N j)) := (LargeTrees.LongChains.strip (S.G j))^[r] (skel (S.G j))
    have hTcard : c * m (S.G j) ≤ (T.card : ℝ) := hj_ih
    rw [Function.iterate_succ_apply']
    change δ * m (S.G j) ≤ ((LargeTrees.LongChains.strip (S.G j) T).card : ℝ)
    have h3c : (3 : ℝ) ≤ c * m (S.G j) :=
      hK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmK) hc.le)
    have h3 : 3 ≤ T.card := by
      by_contra hlt3
      have h2 : T.card < 3 := not_le.1 hlt3
      have hle2 : (T.card : ℝ) ≤ 2 := by
        have : T.card ≤ 2 := by omega
        exact_mod_cast this
      linarith [h3c, hTcard, hle2]
    have hTsub : T ⊆ skel (S.G j) := (strip_iter (hT j) r).1
    have hTlink : Linked (S.G j) T := (strip_iter (hT j) r).2
    have hcov : T ⊆ ball (S.G j) 1 (LargeTrees.LongChains.strip (S.G j) T) := by
      unfold ball
      rw [Function.iterate_one]
      exact Linked.cover hTsub hTlink h3
    by_contra hlt
    have hle : ((LargeTrees.LongChains.strip (S.G j) T).card : ℝ) ≤ δ * m (S.G j) := (not_le.1 hlt).le
    have hball1 : ((ball (S.G j) 1 (LargeTrees.LongChains.strip (S.G j) T)).card : ℝ) ≤ (c / 2) * m (S.G j) :=
      (hj_ball (LargeTrees.LongChains.strip (S.G j) T) hle).1
    have hcard : (T.card : ℝ) ≤ ((ball (S.G j) 1 (LargeTrees.LongChains.strip (S.G j) T)).card : ℝ) :=
      Nat.cast_le.2 (card_le_card hcov)
    have hmpos : (0 : ℝ) < m (S.G j) := by exact_mod_cast (show 0 < m (S.G j) by omega)
    have hcm : c * (m (S.G j) : ℝ) ≤ (c / 2) * m (S.G j) := hTcard.trans (hcard.trans hball1)
    have hcc : c ≤ c / 2 := le_of_mul_le_mul_right hcm hmpos
    linarith [hc, hcc]

end LargeTrees.LongChains
