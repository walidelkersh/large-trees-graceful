import LargeTrees.Rows.Perfect

/-!
# Filling deficits from lists

`frac_of_lists`: weights with loads at most one, whose deficits can be spread over lists of rows with ordinary partners
without charging any ordinary object by more than `δ`, become a perfect fractional tiling.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {S : Type} [DecidableEq S] [Fintype S] {O : Obj S}

theorem load_eq (w : S × S × S → ℝ) (s : S) : load tri w s = ∑ e, if s ∈ tri e then w e else 0 :=
  sum_congr rfl fun e _ => by unfold inc; split <;> simp

theorem link_eq (w : S × S × S → ℝ) (u v : S) : link tri w u v = ∑ e, if u ∈ tri e ∧ v ∈ tri e then w e else 0 :=
  sum_congr rfl fun e _ => by
    unfold inc
    by_cases h1 : u ∈ tri e <;> by_cases h2 : v ∈ tri e <;> simp [h1, h2]

/-- Uniform weight on a list. -/
def uw (L : Finset (S × S × S)) (e : S × S × S) : ℝ := if e ∈ L then 1 / (L.card : ℝ) else 0

omit [Fintype S] in
theorem uw_nonneg (L : Finset (S × S × S)) (e : S × S × S) : 0 ≤ uw L e := by unfold uw; split <;> positivity

theorem sum_uw (L : Finset (S × S × S)) (P : S × S × S → Prop) [DecidablePred P] : ∑ e, (if P e then uw L e else 0) = ((L.filter P).card : ℝ) / L.card := by
  have h1 : ∑ e, (if P e then uw L e else 0) = ∑ e ∈ L.filter P, 1 / (L.card : ℝ) := by
    rw [sum_filter, ← sum_subset (subset_univ L) fun e _ he => by rw [uw, if_neg he, ite_self]]
    exact sum_congr rfl fun e he => by rw [uw, if_pos he]
  rw [h1, sum_const, nsmul_eq_mul, mul_one_div]

theorem frac_of_lists {E I : Finset S} {R : Finset (S × S × S)} {w : S × S × S → ℝ} {L : S → Finset (S × S × S)}
    {r δ c D n q₁ q' : ℝ} (hs : O.Solid I R c D n) (hc : 0 < c) (hD : 0 ≤ D) (hn : 0 < n) (hIE : I ⊆ E) (hr : 0 ≤ r) (hδ0 : 0 ≤ δ)
    (hK : δ * stab c D ≤ r * n) (nn : ∀ e, 0 ≤ w e) (row : ∀ e, w e ≠ 0 → O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E)
    (floor : ∀ e ∈ R, r ≤ w e) (le1 : ∀ s ∈ E, load tri w s ≤ 1) (hLne : ∀ s ∈ E, (L s).Nonempty)
    (hL : ∀ s ∈ E, ∀ e ∈ L s, O.IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ ∀ z ∈ tri e, z ≠ s → z ∈ I)
    (spill : ∀ t ∈ I, ∑ s ∈ E.erase t, (1 - load tri w s) * ((((L s).filter fun e => t ∈ tri e).card : ℝ) / (L s).card) ≤ δ)
    (size : ∀ i, (E.filter fun s => O.part s = i).card = (E.filter fun s => O.part s = 0).card)
    (hq : ∀ u v, u ≠ v → link tri w u v + ∑ s ∈ E, (1 - load tri w s) * ((((L s).filter fun e => u ∈ tri e ∧ v ∈ tri e).card : ℝ) / (L s).card) ≤ q₁)
    (hq' : ∀ u v, u ≠ v → ((R.filter fun e => u ∈ tri e ∧ v ∈ tri e).card : ℝ) * r ≤ q') :
    ∃ w', O.Frac E w' (q₁ + q') := by
  have hδ (s) (hs : s ∈ E) : 0 ≤ 1 - load tri w s := by linarith only [le1 s hs]
  let w' (e : S × S × S) : ℝ := w e + ∑ s ∈ E, (1 - load tri w s) * uw (L s) e
  have hadd (e) : 0 ≤ ∑ s ∈ E, (1 - load tri w s) * uw (L s) e := sum_nonneg fun s hs => mul_nonneg (hδ s hs) (uw_nonneg _ _)
  -- sums of the new weight over a family of rows
  have hsum (P : S × S × S → Prop) [DecidablePred P] : ∑ e, (if P e then w' e else 0) = ∑ e, (if P e then w e else 0) +
      ∑ s ∈ E, (1 - load tri w s) * ((((L s).filter P).card : ℝ) / (L s).card) := by
    have h1 (e) : (if P e then w' e else 0) = (if P e then w e else 0) + ∑ s ∈ E, (1 - load tri w s) * (if P e then uw (L s) e else 0) := by
      dsimp only [w']
      split
      · rfl
      · simp
    rw [sum_congr rfl fun e _ => h1 e, sum_add_distrib, sum_comm]
    congr 1
    exact sum_congr rfl fun s _ => by rw [← mul_sum, sum_uw]
  have hload (t) (ht : t ∈ E) : load tri w' t = 1 + ∑ s ∈ E.erase t, (1 - load tri w s) * ((((L s).filter fun e => t ∈ tri e).card : ℝ) / (L s).card) := by
    rw [load_eq, hsum, ← load_eq, ← add_sum_erase _ _ ht]
    have h1 : (L t).filter (fun e => t ∈ tri e) = L t := filter_true_of_mem fun e he => (hL t ht e he).2.1
    have h2 : ((L t).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (hLne t ht)).ne'
    rw [h1, div_self h2]
    ring
  have hsp0 (t) : 0 ≤ ∑ s ∈ E.erase t, (1 - load tri w s) * ((((L s).filter fun e => t ∈ tri e).card : ℝ) / (L s).card) :=
    sum_nonneg fun s hs => mul_nonneg (hδ s (mem_of_mem_erase hs)) (by positivity)
  refine perfect (w:=w') hs hc hD hn hIE hr hδ0 hK (fun e => add_nonneg (nn e) (hadd e)) (fun e he => ?_)
    (fun e he => (floor e he).trans (le_add_of_nonneg_right (hadd e))) (fun t ht htI => ?_) (fun t ht => ?_) size (fun u v huv => ?_) hq'
  · by_cases h1 : w e = 0
    · have h2 : ∑ s ∈ E, (1 - load tri w s) * uw (L s) e ≠ 0 := fun h2 => he (by dsimp only [w']; rw [h1, h2, add_zero])
      obtain ⟨s, hs', h3⟩ := exists_ne_zero_of_sum_ne_zero h2
      have h4 : e ∈ L s := Classical.byContradiction fun h4 => right_ne_zero_of_mul h3 (if_neg h4)
      obtain ⟨h5, -, h7⟩ := hL s hs' e h4
      refine ⟨h5, fun z hz => ?_⟩
      by_cases h8 : z = s
      · rw [h8]; exact hs'
      · exact hIE (h7 z hz h8)
    · exact row e h1
  · rw [hload t ht, sum_eq_zero fun s hs' => ?_, add_zero]
    have h1 : (L s).filter (fun e => t ∈ tri e) = ∅ := filter_eq_empty_iff.2 fun e he h2 =>
      htI ((hL s (mem_of_mem_erase hs') e he).2.2 t h2 (ne_of_mem_erase hs').symm)
    rw [h1]; simp
  · rw [hload t (hIE ht), sub_add_cancel_left, abs_neg, abs_of_nonneg (hsp0 t)]
    exact spill t ht
  · refine le_trans (le_of_eq ?_) (hq u v huv)
    rw [link_eq, hsum, ← link_eq]

end LargeTrees.Rows
