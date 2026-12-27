import Graceful.Patterns

/-!
# Disjoint choices

`pick`: every job `i` draws a gadget from its own law. If gadgets have at most `r` objects and every
object is used at most `δ` times on average over all jobs, with `r δ ≤ 1/4`, then all jobs can be served by
pairwise disjoint gadgets. This is the local lemma for pairs, proved by counting: adding one job keeps at
least half of the good outcomes.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Function RandomTree.Colour
open scoped Classical

variable {I X V : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V]

/-- Mean of `F x * c (x i) (x j)` when `F` ignores `i` and `j`. -/
theorem mean_pair (P : I → Law X) {i j : I} (hij : i ≠ j) (F : (I → X) → ℝ) (c : X → X → ℝ)
    (hi : ∀ x a, F (update x i a) = F x) (hj : ∀ x a, F (update x j a) = F x) :
    mean (product P) (fun x => F x * c (x i) (x j)) =
      mean (product P) F * mean (P i) (fun a => mean (P j) (fun b => c a b)) := by
  rw [← resample P i]
  have h1 : (fun x : I → X => mean (P i) fun a => F (update x i a) * c (update x i a i) (update x i a j)) =
      fun x => F x * mean (P i) fun a => c a (x j) := by
    funext x
    simp only [hi, update_self, update_of_ne hij.symm]
    exact RandomTree.Colour.mul (P i) _ _
  rw [h1, ← resample P j]
  have h2 : (fun x : I → X => mean (P j) fun b => F (update x j b) * mean (P i) fun a => c a (update x j b j)) =
      fun x => mean (P i) (fun a => mean (P j) (fun b => c a b)) * F x := by
    funext x
    simp only [hj, update_self]
    rw [RandomTree.Colour.mul (P j), ← RandomTree.Colour.exchange, mul_comm]
  rw [h2, RandomTree.Colour.mul, mul_comm]

/-- The gadgets chosen for the jobs in `S` are pairwise disjoint. -/
def Clear (s : I → X → Finset V) (S : Finset I) (x : I → X) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i (x i)) (s j (x j))

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] in
theorem Clear.congr {s : I → X → Finset V} {S : Finset I} {x y : I → X} (h : ∀ i ∈ S, x i = y i) :
    Clear s S x = Clear s S y := propext <|
  forall₂_congr fun i hi => forall₂_congr fun j hj => by rw [h i hi, h j hj]

/-- Average use of `v` by job `i`. -/
def use (P : I → Law X) (s : I → X → Finset V) (i : I) (v : V) : ℝ :=
  mean (P i) fun a => if v ∈ s i a then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem use_nonneg (P : I → Law X) (s : I → X → Finset V) (i : I) (v : V) : 0 ≤ use P s i v :=
  sum_nonneg fun a _ => mul_nonneg ((P i).pos a) (by dsimp only; split <;> norm_num)

/-- **Disjoint choices.** -/
theorem pick (P : I → Law X) (s : I → X → Finset V) {r δ : ℝ}
    (hr : ∀ i a, (P i).mass a ≠ 0 → ((s i a).card : ℝ) ≤ r) (hδ : ∀ v, ∑ i, use P s i v ≤ δ)
    (h : r*δ ≤ 1/4) (hδ0 : 0 ≤ δ) :
    ∃ f : I → X, (∀ i, (P i).mass (f i) ≠ 0) ∧ ∀ i j, i ≠ j → Disjoint (s i (f i)) (s j (f j)) := by
  let ind : Finset I → (I → X) → ℝ := fun S x => if Clear s S x then 1 else 0
  let Z : Finset I → ℝ := fun S => mean (product P) (ind S)
  let hit : I → I → (I → X) → ℝ := fun i j x => if Disjoint (s i (x i)) (s j (x j)) then 0 else 1
  have ind0 (S x) : 0 ≤ ind S x := by simp only [ind]; split <;> norm_num
  have hit0 (i j x) : 0 ≤ hit i j x := by simp only [hit]; split <;> norm_num
  have Z0 (S) : 0 ≤ Z S := sum_nonneg fun x _ => mul_nonneg ((product P).pos x) (ind0 S x)
  have ur (i) : ∑ v, use P s i v ≤ r := by
    rw [show ∑ v, use P s i v = mean (P i) fun a => ∑ v, if v ∈ s i a then (1:ℝ) else 0 from
      (mean_sum _ _).symm, ← constant (P i) r]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : (P i).mass a = 0
    · rw [ha, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ ((P i).pos a)
      dsimp only
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
      exact hr i a ha
  -- a clash of two jobs
  have clash {i j : I} (hij : i ≠ j) (T : Finset I) (hi : i ∉ T) (hj : j ∉ T) :
      mean (product P) (fun x => ind T x * hit i j x) ≤ Z T * ∑ v, use P s i v * use P s j v := by
    have hF (k : I) (hk : k ∉ T) (x : I → X) (a : X) : ind T (update x k a) = ind T x := by
      simp only [ind]
      rw [Clear.congr fun l hl => update_of_ne (ne_of_mem_of_not_mem hl hk) _ _]
    rw [mean_pair P hij (ind T) (fun a b => if Disjoint (s i a) (s j b) then 0 else 1) (hF i hi) (hF j hj)]
    refine mul_le_mul_of_nonneg_left ?_ (Z0 T)
    have h1 (a b : X) : (if Disjoint (s i a) (s j b) then (0:ℝ) else 1) ≤
        ∑ v, (if v ∈ s i a then (1:ℝ) else 0) * if v ∈ s j b then 1 else 0 := by
      have h2 (v) : 0 ≤ (if v ∈ s i a then (1:ℝ) else 0) * if v ∈ s j b then 1 else 0 :=
        mul_nonneg (by split <;> norm_num) (by split <;> norm_num)
      by_cases h3 : Disjoint (s i a) (s j b)
      · rw [if_pos h3]; exact sum_nonneg fun v _ => h2 v
      · obtain ⟨v, h4, h5⟩ := not_disjoint_iff.1 h3
        refine le_trans ?_ (single_le_sum (fun v _ => h2 v) (mem_univ v))
        rw [if_neg h3, if_pos h4, if_pos h5, one_mul]
    refine (mono (P i) fun a => mono (P j) fun b => h1 a b).trans (le_of_eq ?_)
    simp only [mean_sum, RandomTree.Colour.mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [mul_comm _ (mean (P j) _), RandomTree.Colour.mul]
    exact mul_comm _ _
  -- adding a job keeps half of the good outcomes
  have step : ∀ n, ∀ S : Finset I, S.card = n → ∀ i ∉ S, Z S ≤ 2*Z (insert i S) := by
    intro n
    induction n with
    | zero =>
      intro S hS i _
      obtain rfl := card_eq_zero.1 hS
      have h1 : ∀ S : Finset I, S.card ≤ 1 → Z S = 1 := fun S hS => by
        rw [← constant (product P) 1]
        refine congrArg (mean (product P)) (funext fun x => (if_pos fun a ha b hb hab => ?_ : ind S x = 1))
        exact absurd (card_le_one.1 hS a ha b hb) hab
      rw [h1 _ (by simp), h1 _ (by simp)]
      norm_num
    | succ n ih =>
      intro S hS i hi
      have h1 (x) : ind S x ≤ ind (insert i S) x + ∑ j ∈ S, ind (S.erase j) x * hit i j x := by
        have h0 : 0 ≤ ∑ j ∈ S, ind (S.erase j) x * hit i j x :=
          sum_nonneg fun j _ => mul_nonneg (ind0 _ _) (hit0 _ _ _)
        by_cases h2 : Clear s S x
        · by_cases h3 : ∀ j ∈ S, Disjoint (s i (x i)) (s j (x j))
          · have h4 : Clear s (insert i S) x := by
              intro a ha b hb hab
              rcases mem_insert.1 ha with ea | ha' <;> rcases mem_insert.1 hb with eb | hb'
              · exact absurd (ea.trans eb.symm) hab
              · rw [ea]; exact h3 b hb'
              · rw [eb]; exact (h3 a ha').symm
              · exact h2 a ha' b hb' hab
            simp only [ind, if_pos h2, if_pos h4]
            linarith only [h0]
          · push_neg at h3
            obtain ⟨j, hj, h4⟩ := h3
            have h5 : Clear s (S.erase j) x := fun a ha b hb => h2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
            have h6 : (1:ℝ) ≤ ∑ j ∈ S, ind (S.erase j) x * hit i j x := by
              refine le_trans ?_ (single_le_sum (f:=fun j => ind (S.erase j) x * hit i j x)
                (fun j _ => mul_nonneg (ind0 _ _) (hit0 _ _ _)) hj)
              simp only [ind, hit, if_pos h5, if_neg h4, mul_one, le_refl]
            have h7 := ind0 (insert i S) x
            have h8 : ind S x = 1 := if_pos h2
            linarith only [h6, h7, h8]
        · have h7 := ind0 (insert i S) x
          have h8 : ind S x = 0 := if_neg h2
          linarith only [h0, h7, h8]
      have h2 : Z S ≤ Z (insert i S) + ∑ j ∈ S, 2 * Z S * ∑ v, use P s i v * use P s j v := by
        refine (mono (product P) h1).trans ?_
        rw [RandomTree.Colour.add]
        refine add_le_add le_rfl ?_
        have h3 : mean (product P) (fun x => ∑ j ∈ S, ind (S.erase j) x * hit i j x) =
            ∑ j ∈ S, mean (product P) (fun x => ind (S.erase j) x * hit i j x) := by
          simp only [mean, mul_sum]
          exact sum_comm
        rw [h3]
        refine sum_le_sum fun j hj => ?_
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        refine (clash hij _ (fun h => hi (mem_of_mem_erase h)) (not_mem_erase j S)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun v _ => mul_nonneg (use_nonneg _ _ _ _) (use_nonneg _ _ _ _))
        have h4 := ih (S.erase j) (by rw [card_erase_of_mem hj, hS]; rfl) j (not_mem_erase j S)
        rwa [insert_erase hj] at h4
      have h3 : ∑ j ∈ S, ∑ v, use P s i v * use P s j v ≤ 1/4 := by
        rw [sum_comm]
        calc ∑ v, ∑ j ∈ S, use P s i v * use P s j v ≤ ∑ v, use P s i v * δ := sum_le_sum fun v _ => by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
                fun j _ _ => use_nonneg _ _ _ _).trans (hδ v)) (use_nonneg _ _ _ _)
          _ ≤ r * δ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ur i) hδ0
          _ ≤ 1/4 := h
      rw [← mul_sum] at h2
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two (Z0 S))
      linarith only [h2, h4]
  have pos : ∀ S : Finset I, 0 < Z S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : Z ∅ = 1 := by
        rw [← constant (product P) 1]
        exact congrArg (mean (product P)) (funext fun x => (if_pos fun a ha => absurd ha (not_mem_empty a) : ind ∅ x = 1))
      rw [h1]; exact one_pos
    | insert i S hi ih => linarith only [ih, step _ S rfl i hi]
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (pos univ).ne'
  refine ⟨x, fun i => ?_, fun i j hij => ?_⟩
  · exact prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i (mem_univ i)
  · exact Classical.byContradiction fun h1 => right_ne_zero_of_mul hx
      (if_neg fun h2 => h1 (h2 i (mem_univ i) j (mem_univ j) hij))

end LargeTrees.Rows
