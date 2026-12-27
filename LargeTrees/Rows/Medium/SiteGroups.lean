import LargeTrees.Rows.Medium.Draw

/-!
# Groups of sites

The sites split into groups of comparable size; copies in a group carry equal weights.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

section
variable {I : Type} [DecidableEq I] {w : I → ℝ} {M t : ℝ}

theorem pick_part (hw : ∀ i, w i ≤ M) (hM : 0 ≤ M) (ht : 0 ≤ t) (S : Finset I) (h : t ≤ ∑ i ∈ S, w i) :
    ∃ S' ⊆ S, t ≤ ∑ i ∈ S', w i ∧ ∑ i ∈ S', w i ≤ t + M := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, h, by rw [sum_empty]; positivity⟩
  | @insert a S ha ih =>
    by_cases h1 : t ≤ ∑ i ∈ S, w i
    · obtain ⟨S', h2, h3⟩ := ih h1
      exact ⟨S', h2.trans (subset_insert _ _), h3⟩
    · refine ⟨insert a S, Subset.rfl, h, ?_⟩
      rw [sum_insert ha]
      linarith only [hw a, not_le.1 h1]

theorem split_parts (hw : ∀ i, w i ≤ M) (hM : 0 ≤ M) (ht : 0 ≤ t) (L : ℕ) : ∀ S : Finset I, L * (t + M) ≤ ∑ i ∈ S, w i →
    ∃ G : ℕ → Finset I, (∀ j < L, G j ⊆ S ∧ t ≤ ∑ i ∈ G j, w i) ∧ ∀ i < L, ∀ j < i, Disjoint (G j) (G i) := by
  induction L with
  | zero => exact fun S _ => ⟨fun _ => ∅, fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ L ih =>
    intro S hS
    push_cast at hS
    have h0 : 0 ≤ (L:ℝ) * (t + M) := by positivity
    obtain ⟨S', h1, h2, h3⟩ := pick_part hw hM ht S (by linarith only [hS, h0, hM])
    obtain ⟨G, h4, h5⟩ := ih (S \ S') (by
      have := sum_sdiff (f:=w) h1
      linarith only [this, hS, h3])
    refine ⟨fun j => if j < L then G j else S', fun j hj => ?_, fun i hi j hj => ?_⟩
    · dsimp only
      split
      · next h => exact ⟨(h4 j h).1.trans sdiff_subset, (h4 j h).2⟩
      · exact ⟨h1, h2⟩
    · have hjL : j < L := by omega
      dsimp only
      rw [if_pos hjL]
      split
      · next h => exact h5 i h j hj
      · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 ((h4 j hjL).1 hx)).2 hx'
end

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {σ : C → I} {L : ℕ} {g : ℝ}

/-- Groups of sites with equal weights on their copies. -/
structure Grps (σ : C → I) (L : ℕ) (g : ℝ) (Gs : ℕ → Finset I) (θ : C → ℝ) : Prop where
  nn : ∀ c, 0 ≤ θ c
  one : ∀ j < L, ∑ i ∈ Gs j, tw θ σ i = 1
  dis : ∀ i < L, ∀ j < i, Disjoint (Gs j) (Gs i)
  le : ∀ c, θ c ≤ 1 / g
  big : ∀ j < L, g ≤ ((cps σ (Gs j)).card : ℝ)
  eq : ∀ j < L, ∀ c ∈ cps σ (Gs j), θ c = 1 / ((cps σ (Gs j)).card : ℝ)

theorem groups {M : ℝ} (hM : 0 ≤ M) (hg : 0 < g) (hσ : ∀ i, ((univ.filter fun c => σ c = i).card : ℝ) ≤ M) (h : L * (g + M) ≤ (Fintype.card C : ℝ)) :
    ∃ Gs θ, Grps σ L g Gs θ := by
  have hall : ∑ i ∈ (univ : Finset I), ((univ.filter fun c => σ c = i).card : ℝ) = Fintype.card C := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f:=σ) (s:=univ) (t:=univ) fun _ _ => mem_coe.2 (mem_univ _), card_univ]
  obtain ⟨Gs, h1, h2⟩ := split_parts hσ hM hg.le L univ (by rw [hall]; exact h)
  have hk (j : ℕ) : ∑ i ∈ Gs j, ((univ.filter fun c => σ c = i).card : ℝ) = ((cps σ (Gs j)).card : ℝ) := by
    rw [← ks_sum]
    unfold ks
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hbig (j) (hj : j < L) : g ≤ ((cps σ (Gs j)).card : ℝ) := by rw [← hk]; exact (h1 j hj).2
  let θ (c : C) : ℝ := ∑ j ∈ range L, if σ c ∈ Gs j then 1 / ((cps σ (Gs j)).card : ℝ) else 0
  have heq (j) (hj : j < L) (c) (hc : c ∈ cps σ (Gs j)) : θ c = 1 / ((cps σ (Gs j)).card : ℝ) := by
    have h3 := (mem_filter.1 hc).2
    simp only [θ]
    rw [sum_eq_single j (fun i hi hij => if_neg fun h4 => ?_) (fun h4 => absurd (mem_range.2 hj) h4), if_pos h3]
    rcases Nat.lt_or_ge i j with h5 | h5
    · exact disjoint_left.1 (h2 j hj i h5) h4 h3
    · exact disjoint_left.1 (h2 i (mem_range.1 hi) j (by omega)) h3 h4
  refine ⟨Gs, θ, fun c => sum_nonneg fun j _ => by split <;> positivity, fun j hj => ?_, h2, fun c => ?_, hbig, heq⟩
  · have h3 := sum_tw (θ:=θ) (σ:=σ) (Gs j) fun _ => 1
    simp only [mul_one] at h3
    rw [h3, sum_congr rfl (heq j hj), sum_const, nsmul_eq_mul, mul_one_div, div_self (hg.trans_le (hbig j hj)).ne']
  · by_cases h3 : ∃ j < L, σ c ∈ Gs j
    · obtain ⟨j, hj, h4⟩ := h3
      rw [heq j hj c (mem_filter.2 ⟨mem_univ _, h4⟩)]
      exact one_div_le_one_div_of_le hg (hbig j hj)
    · push_neg at h3
      have : θ c = 0 := sum_eq_zero fun j hj => if_neg (h3 j (mem_range.1 hj))
      rw [this]; positivity

omit [Fintype I] in
/-- Weight of one site. -/
theorem Grps.site {Gs : ℕ → Finset I} {θ : C → ℝ} (h : Grps σ L g Gs θ) (i : I) : tw θ σ i ≤ ((univ.filter fun c => σ c = i).card : ℝ) / g := by
  unfold tw
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (1/g) fun c _ => h.le c).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, mul_one_div]

end LargeTrees.Rows
