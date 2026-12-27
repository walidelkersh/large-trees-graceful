import LargeTrees.Place.LocalEvents

/-!
# Independent uniform offsets

Placements are translated by independent offsets, uniform on `Fin w`. An event that leaves at most `k`
values for one offset has probability at most `k/w`, and two such offsets give `k*k'/w^2`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree.Colour LargeTrees.Rows
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {w : ℕ} (hw : 0 < w)

/-- Uniform law on `Fin w`. -/
def unif (w : ℕ) (hw : 0 < w) : Law (Fin w) where
  mass _ := 1/w
  pos _ := by positivity
  total := by
    have h : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Independent uniform offsets. -/
def offs (V : Type) [Fintype V] [DecidableEq V] (w : ℕ) (hw : 0 < w) : Law (V → Fin w) :=
  product fun _ => unif w hw

theorem prob_unif (Q : Fin w → Prop) : prob (unif w hw) Q = ((univ.filter Q).card : ℝ)/w := by
  rw [prob_eq]
  show ∑ j, 1/(w:ℝ) * (if Q j then (1:ℝ) else 0) = _
  rw [← mul_sum, sum_boole]
  ring

theorem prob_offs (v : V) (Q : Fin w → Prop) :
    prob (offs V w hw) (fun X => Q (X v)) = ((univ.filter Q).card : ℝ)/w := by
  rw [← prob_unif hw, prob_eq, prob_eq]
  exact mean_at (fun _ : V => unif w hw) v fun j => if Q j then (1:ℝ) else 0

theorem prob_one_le {B : Type} [Fintype B] (p : Law B) (U : B → Prop) : prob p U ≤ 1 := by
  rw [prob_eq]
  refine (RandomTree.Colour.mono p fun x => ?_).trans (constant p 1).le
  split <;> norm_num

theorem prob_zero {B : Type} [Fintype B] (p : Law B) {U : B → Prop} (h : ∀ x, ¬ U x) : prob p U = 0 := by
  rw [prob_eq]
  exact sum_eq_zero fun x _ => by dsimp only; rw [if_neg (h x), mul_zero]

/-- One offset has at most `k` values. -/
theorem one_offset (v : V) {Q Q' : (V → Fin w) → Prop} {k : ℕ}
    (hk : ∀ X, ∃ S : Finset (Fin w), S.card ≤ k ∧ ∀ j, Q (update X v j) → j ∈ S)
    (hQ : ∀ X j, Q (update X v j) → Q' X) :
    prob (offs V w hw) Q ≤ (k:ℝ)/w * prob (offs V w hw) Q' := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [prob_eq, prob_eq, offs, ← RandomTree.Colour.resample (fun _ : V => unif w hw) v]
  have h : (k:ℝ)/w * mean (product fun _ : V => unif w hw) (fun X => if Q' X then (1:ℝ) else 0) =
      mean (product fun _ : V => unif w hw) fun X => (k:ℝ)/w * if Q' X then (1:ℝ) else 0 := by
    simp only [mean, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  refine RandomTree.Colour.mono _ fun X => ?_
  rw [← prob_eq (unif w hw) fun j => Q (update X v j), prob_unif]
  by_cases h1 : Q' X
  · rw [if_pos h1, mul_one]
    obtain ⟨S, h2, h3⟩ := hk X
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans (card_le_card fun j hj => ?_) h2)) hw'.le
    exact h3 j (mem_filter.1 hj).2
  · rw [if_neg h1, mul_zero, filter_false_of_mem fun j _ hj => h1 (hQ X j hj), card_empty,
      Nat.cast_zero, zero_div]

/-- Two offsets have at most `k` and `k'` values. -/
theorem two_offsets {u v : V} {Q Q' : (V → Fin w) → Prop} {k k' : ℕ}
    (hk : ∀ X, ∃ S : Finset (Fin w), S.card ≤ k ∧ ∀ j, Q (update X v j) → j ∈ S)
    (hQ : ∀ X j, Q (update X v j) → Q' X)
    (hk' : ∀ X, ∃ S : Finset (Fin w), S.card ≤ k' ∧ ∀ j, Q' (update X u j) → j ∈ S) :
    prob (offs V w hw) Q ≤ (k:ℝ)/w * ((k':ℝ)/w) := by
  refine (one_offset hw v hk hQ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (one_offset hw u (Q':=fun _ => True) hk' fun _ _ _ => trivial).trans ?_
  have h := mul_le_mul_of_nonneg_left (prob_one_le (offs V w hw) fun _ => True)
    (by positivity : (0:ℝ) ≤ (k':ℝ)/w)
  rwa [mul_one] at h

/-- Values of a translated offset in a set. -/
theorem shift_card (a : ℕ) {e : ℕ} (he : 1 ≤ e) (S : Finset ℕ) :
    (univ.filter fun j : Fin w => a + e*j.val ∈ S).card ≤ S.card :=
  card_le_card_of_injOn (fun j => a + e*j.val) (fun _ hj => (mem_filter.1 hj).2) fun _ _ _ _ h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel h))

/-- A translated offset at a given distance. -/
theorem dist_card (a b d : ℕ) {e : ℕ} (he : 1 ≤ e) :
    (univ.filter fun j : Fin w => max (a + e*j.val) b - min (a + e*j.val) b = d).card ≤ 2 := by
  refine (card_le_card fun j hj => ?_).trans ((shift_card (w:=w) a he {b + d, b - d}).trans card_le_two)
  have h := (mem_filter.1 hj).2
  refine mem_filter.2 ⟨mem_univ _, mem_insert.2 ?_⟩
  rw [mem_singleton]
  omega

/-- Union bound over a finite set. -/
theorem prob_union {B J : Type} [Fintype B] (p : Law B) (U : B → Prop) (T : Finset J)
    (W : J → B → Prop) (h : ∀ x, U x → ∃ j ∈ T, W j x) : prob p U ≤ ∑ j ∈ T, prob p (W j) := by
  simp only [prob_eq]
  rw [← sum_coe_sort T, ← mean_sum]
  refine RandomTree.Colour.mono p fun x => ?_
  have h0 (j : T) : (0:ℝ) ≤ if W j x then (1:ℝ) else 0 := by split <;> norm_num
  by_cases hU : U x
  · obtain ⟨j, hj, hx⟩ := h x hU
    rw [if_pos hU]
    calc (1:ℝ) = if W (⟨j, hj⟩ : T) x then (1:ℝ) else 0 := (if_pos hx).symm
      _ ≤ _ := single_le_sum (f:=fun j : T => if W j x then (1:ℝ) else 0) (fun j _ => h0 j) (mem_univ _)
  · rw [if_neg hU]
    exact sum_nonneg fun j _ => h0 j

end LargeTrees.Place
