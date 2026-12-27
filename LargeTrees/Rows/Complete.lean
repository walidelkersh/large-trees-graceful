import LargeTrees.Round.Many
import LargeTrees.Rows.Reserve

/-!
# Rows: from a fractional tiling to a tiling

A perfect fractional tiling with small pair weights rounds to a tiling of all but `η` of the objects
(`almost`), and the reserve completes it (`complete`).
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {S : Type} [DecidableEq S]

/-- The objects of a triple. -/
def tri (e : S × S × S) : Finset S := {e.1, e.2.1, e.2.2}

/-- A perfect fractional tiling of `E` by rows with pair weights `≤ q`. -/
structure Obj.Frac [Fintype S] (O : Obj S) (E : Finset S) (w : S × S × S → ℝ) (q : ℝ) : Prop where
  nn : ∀ e, 0 ≤ w e
  row : ∀ e, w e ≠ 0 → O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E
  load : ∀ s ∈ E, load tri w s = 1
  link : ∀ u v, u ≠ v → link tri w u v ≤ q

variable {O : Obj S}

theorem Obj.IsRow.val {a y d : S} (h : O.IsRow a y d) :
    (tri (a, y, d)).val = {a} + {y} + {d} ∧ (tri (a, y, d)).card = 3 := by
  obtain ⟨h0, h1, h2, _⟩ := h
  have hay : a ≠ y := by rintro rfl; rw [h0] at h1; simp at h1
  have had : a ≠ d := by rintro rfl; rw [h0] at h2; simp at h2
  have hyd : y ≠ d := by rintro rfl; rw [h1] at h2; simp at h2
  have h3 : ({a, y, d} : Finset S) = ({a} ∪ {y}) ∪ {d} := by ext; simp [or_assoc]
  have h4 : Disjoint ({a} : Finset S) {y} := by simpa using hay.symm
  have h5 : Disjoint ({a} ∪ {y} : Finset S) {d} := by simp [had.symm, hyd.symm]
  constructor
  · show ({a, y, d} : Finset S).val = _
    rw [h3, val_union h5, val_union h4]
    rfl
  · exact card_eq_three.2 ⟨a, y, d, hay, had, hyd, rfl⟩

/-- **Almost perfect tiling.** -/
theorem almost {η : ℝ} (hη : 0 < η) : ∃ q : ℝ, 0 < q ∧ ∃ n₀ : ℕ, ∀ (S : Type) [Fintype S]
    [DecidableEq S] (O : Obj S) (E : Finset S) (w : S × S × S → ℝ), O.Frac E w q → n₀ ≤ E.card →
    ∃ F ⊆ E, F.val ∈ O.T ∧ ((E \ F).card : ℝ) ≤ η * E.card := by
  obtain ⟨q, γ, hq, hγ, main⟩ := LargeTrees.Round.round_many (k:=3) (K:=1) (ε:=η/3) (by norm_num)
    one_pos (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((Real.log (2 * Fintype.card Unit + 1) + 1) / γ)
  refine ⟨q, hq, max n₀ 1, fun S _ _ O E w hw hn => ?_⟩
  have hE : (0 : ℝ) < E.card := by exact_mod_cast (le_max_right n₀ 1).trans hn
  let good : S × S × S → Prop := fun e => O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E
  let c : Unit → S × S × S → ℝ := fun _ e => if good e then 1 else 0
  have hwc : ∑ e, w e * c () e = ∑ e, w e := sum_congr rfl fun e _ => by
    by_cases he : w e = 0
    · simp [he]
    · simp only [c, if_pos (show good e from hw.row e he), mul_one]
  have hout (s : S) (hs : s ∉ E) : load tri w s = 0 := sum_eq_zero fun e _ => by
    by_cases he : w e = 0
    · simp [he]
    · have : s ∉ tri e := fun h => hs ((hw.row e he).2 h)
      simp [inc, this]
  -- three times the total weight is the number of objects
  have htot : 3 * ∑ e, w e = E.card := by
    have h1 : ∑ s, load tri w s = E.card := by
      rw [← sum_subset (subset_univ E) fun s _ hs => hout s hs, sum_congr rfl hw.load]
      simp
    rw [← h1]
    unfold load
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_inc tri e (fun _ => w e), sum_const, nsmul_eq_mul]
    by_cases he : w e = 0
    · simp [he]
    · rw [(hw.row e he).1.val.2]; norm_num
  have hlog : 1 * (Real.log (2 * Fintype.card Unit + 1) + 1) ≤ γ * E.card := by
    have h1 : (n₀ : ℝ) ≤ E.card := by exact_mod_cast (le_max_left n₀ 1).trans hn
    have h2 := (div_le_iff₀ hγ).1 (hn₀.trans h1)
    linarith
  obtain ⟨M, hM, hMj⟩ := main S (S × S × S) Unit tri w c E.card 1 hE one_pos
    (fun e => ⟨e.1, by simp [tri]⟩) (fun e => by exact_mod_cast card_le_three) hw.nn
    (fun s => by
      by_cases hs : s ∈ E
      · exact (hw.load s hs).le
      · rw [hout s hs]; exact zero_le_one)
    hw.link (fun _ e => by simp only [c]; split <;> simp)
    (fun _ => by rw [hwc]; linarith) hlog
  have h1 := hMj ()
  rw [hwc] at h1
  let M' := M.filter good
  have hdis : (M' : Set (S × S × S)).PairwiseDisjoint tri := fun e he f hf hne =>
    hM e (mem_filter.1 he).1 f (mem_filter.1 hf).1 hne
  have hsum : ∑ e ∈ M, c () e = M'.card := by
    simp only [c, M', card_filter, Nat.cast_sum]
    exact sum_congr rfl fun e _ => by split <;> simp
  refine ⟨M'.biUnion tri, biUnion_subset.2 fun e he => (mem_filter.1 he).2.2, ?_, ?_⟩
  · rw [val_eq_sum, sum_biUnion hdis]
    refine O.T.sum_mem fun e he => ?_
    have h2 := (mem_filter.1 he).2.1
    rw [← val_eq_sum, h2.val.1]
    exact h2.mem
  · have h2 : (M'.biUnion tri).card = 3 * M'.card := by
      rw [card_biUnion fun e he f hf hne => hdis he hf hne,
        sum_congr rfl fun e he => (mem_filter.1 he).2.1.val.2, sum_const, smul_eq_mul, mul_comm]
    have h3 : M'.biUnion tri ⊆ E := biUnion_subset.2 fun e he => (mem_filter.1 he).2.2
    rw [card_sdiff h3, Nat.cast_sub (card_le_card h3), h2]
    rw [hsum] at h1
    push_cast
    linarith [(abs_le.1 h1).1]

/-- **Completion.** With a reserve in place, a perfect fractional tiling of the remaining objects
with small pair weights gives a tiling of all objects. -/
theorem complete {c : ℝ} (hc : 0 < c) : ∃ q : ℝ, 0 < q ∧ ∃ n₀ : ℕ, ∀ (S : Type) [Fintype S]
    [DecidableEq S] (O : Obj S) (E H R Q : Finset S) (w : S × S × S → ℝ) (l κ : ℕ), Disjoint R Q →
    Disjoint H (R ∪ Q) → H ∪ (R ∪ Q) ⊆ E →
    (∀ B ⊆ Q, (∀ j, O.cnt B.val j = 2*l) → H.val + (R.val + (Q \ B).val) ∈ O.T) →
    (∀ s ∈ E, Supply Q κ (fun X => X.card = 2 ∧ {s} + X.val ∈ O.T)) →
    (∀ θ, Supply Q κ (O.Typed θ)) → 30*l ≤ κ → Balanced (O.cnt E.val) →
    O.Frac (E \ (H ∪ (R ∪ Q))) w q → n₀ ≤ (E \ (H ∪ (R ∪ Q))).card → c * E.card ≤ l →
    E.val ∈ O.T := by
  obtain ⟨q, hq, n₀, h⟩ := almost (show 0 < c/3 by positivity)
  refine ⟨q, hq, n₀, fun S _ _ O E H R Q w l κ hRQ hH hE ready thr rows hκ hbal hw hn hl => ?_⟩
  obtain ⟨F, hF, hFT, hFc⟩ := h S O _ w hw hn
  refine finish hRQ hH hE ready thr rows hκ hbal hF hFT ?_
  have h1 : ((E \ (H ∪ (R ∪ Q))).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card sdiff_subset
  have h2 : (3:ℝ) * ((E \ (H ∪ (R ∪ Q))) \ F).card ≤ l := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  exact_mod_cast h2

end LargeTrees.Rows
