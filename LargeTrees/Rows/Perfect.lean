import LargeTrees.Rows.Correct

/-!
# Rows: perfect fractional tilings

`perfect`: row weights whose loads are exact outside the ordinary objects `I` and within `δ` of one
on `I`, with a floor `r` on the ordinary rows `R`, can be corrected to a perfect fractional tiling.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {S : Type} [DecidableEq S] {O : Obj S}

/-- Constant in `stable`. -/
def stab (c C : ℝ) : ℝ := 6*C/c + 3*C*(1 + 3*C^2/c)/c

/-- What the correction needs to know about the ordinary rows. -/
structure Obj.Solid (O : Obj S) (I : Finset S) (R : Finset (S × S × S)) (c C n : ℝ) : Prop where
  row : ∀ e ∈ R, O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I
  size : (I.card : ℝ) ≤ C * n
  cls : ∀ j, c * n ≤ ((O.grp I j).card : ℝ)
  spread : ∀ p : S → ℝ, ∀ j, ∑ s ∈ O.grp I j, ∑ t ∈ O.grp I j, |p s - p t| ≤
    C * ∑ e ∈ R, |tot p e|
  rich : ∀ θ, ∃ Z, O.Rich I R c C n θ Z

theorem one_per_part {e : S × S × S} (h : O.IsRow e.1 e.2.1 e.2.2) {E : Finset S}
    (hE : tri e ⊆ E) (i : Fin 3) : ∑ s ∈ E.filter (fun s => O.part s = i), inc tri s e = 1 := by
  rw [sum_filter]
  have h1 : ∑ s ∈ E, (if O.part s = i then inc tri s e else 0) =
      ∑ s ∈ tri e, if O.part s = i then (1:ℝ) else 0 := by
    rw [← sum_subset hE fun s _ hs => by simp [inc, hs]]
    exact sum_congr rfl fun s hs => by simp [inc, hs]
  rw [h1, h.sum_tri]
  obtain ⟨h0, h1, h2, _⟩ := h
  simp only [tot, h0, h1, h2]
  fin_cases i <;> simp

theorem perfect [Fintype S] {E I : Finset S} {R : Finset (S × S × S)} {w : S × S × S → ℝ}
    {r δ c C n q q' : ℝ} (hs : O.Solid I R c C n) (hc : 0 < c) (hC : 0 ≤ C) (hn : 0 < n)
    (hIE : I ⊆ E) (hr : 0 ≤ r) (hδ0 : 0 ≤ δ) (hK : δ * stab c C ≤ r * n)
    (nn : ∀ e, 0 ≤ w e) (row : ∀ e, w e ≠ 0 → O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E)
    (floor : ∀ e ∈ R, r ≤ w e) (exact_ : ∀ s ∈ E, s ∉ I → load tri w s = 1)
    (near : ∀ s ∈ I, |1 - load tri w s| ≤ δ)
    (size : ∀ i, (E.filter fun s => O.part s = i).card = (E.filter fun s => O.part s = 0).card)
    (hq : ∀ u v, u ≠ v → link tri w u v ≤ q)
    (hq' : ∀ u v, u ≠ v → ((R.filter fun e => u ∈ tri e ∧ v ∈ tri e).card : ℝ) * r ≤ q') :
    ∃ w', O.Frac E w' (q + q') := by
  have hT (i : Fin 3) : ∑ s ∈ I.filter (fun s => O.part s = i), (1 - load tri w s) =
      (E.filter fun s => O.part s = 0).card - ∑ e, w e := by
    rw [sum_subset (filter_subset_filter _ hIE) fun s hs hs' => by
      rw [exact_ s (mem_filter.1 hs).1 fun h => hs' (mem_filter.2 ⟨h, (mem_filter.1 hs).2⟩),
        sub_self], sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, size i]
    congr 1
    unfold load
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum]
    by_cases he : w e = 0
    · rw [he, zero_mul]
    · rw [one_per_part (row e he).1 (row e he).2, mul_one]
  obtain ⟨w', h1, h2, h3, h4⟩ := correct hs.row hr floor near hT fun p => by
    obtain ⟨α, hα, h⟩ := stable (p:=p) hc hC hn le_rfl hs.size hs.cls (hs.spread p) hs.rich
    refine ⟨α, hα, (mul_le_mul_of_nonneg_left h hδ0).trans ?_⟩
    have h5 : 0 ≤ ∑ e ∈ R, |tot p e| := sum_nonneg fun _ _ => abs_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hK h5
    rw [← mul_div_assoc, div_le_iff₀ hn]
    unfold stab at h6
    linarith only [h6]
  have hle (e : S × S × S) : w' e ≤ w e + if e ∈ R then r else 0 := by
    by_cases he : e ∈ R
    · rw [if_pos he]; exact (h2 e he).2
    · rw [if_neg he, h1 e he, add_zero]
  refine ⟨w', fun e => ?_, fun e he => ?_, fun s hs => ?_, fun u v huv => ?_⟩
  · by_cases he : e ∈ R
    · exact (h2 e he).1
    · rw [h1 e he]; exact nn e
  · by_cases h : e ∈ R
    · exact ⟨(hs.row e h).1, (hs.row e h).2.trans hIE⟩
    · exact row e (by rwa [← h1 e h])
  · by_cases h : s ∈ I
    · exact h3 s h
    · rw [h4 s h]; exact exact_ s hs h
  · have h5 : link tri w' u v ≤ link tri w u v +
        ((R.filter fun e => u ∈ tri e ∧ v ∈ tri e).card : ℝ) * r := by
      have h6 : ((R.filter fun e => u ∈ tri e ∧ v ∈ tri e).card : ℝ) * r =
          ∑ e, if e ∈ R then (if u ∈ tri e ∧ v ∈ tri e then r else 0) else 0 := by
        rw [sum_ite_mem, univ_inter, ← nsmul_eq_mul, ← sum_const, sum_filter]
      rw [h6]
      unfold link load
      rw [← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      have h7 := hle e
      by_cases hu : u ∈ tri e <;> by_cases hv : v ∈ tri e <;> simp [inc, hu, hv]
      exact h7
    exact h5.trans (add_le_add (hq u v huv) (hq' u v huv))

end LargeTrees.Rows
