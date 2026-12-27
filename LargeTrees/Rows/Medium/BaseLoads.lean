import LargeTrees.Rows.Medium.Copies

/-!
# Loads on copies, labels and lengths after edits
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

section
variable {S : Type} [DecidableEq S] [Fintype S] {O : Obj S}

/-- Weights restricted to the rows inside `E`. -/
def cut (w : S × S × S → ℝ) (E : Finset S) (e : S × S × S) : ℝ := if tri e ⊆ E then w e else 0

omit [Fintype S] in
theorem cut_nonneg {w : S × S × S → ℝ} (hw : ∀ e, 0 ≤ w e) (E : Finset S) (e) : 0 ≤ cut w E e := by unfold cut; split; exact hw e; exact le_rfl

/-- Deficits have the same total in every part. -/
theorem deficit_total {w : S × S × S → ℝ} {E : Finset S} (hrow : ∀ e, w e ≠ 0 → O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ E)
    (size : ∀ i, (E.filter fun s => O.part s = i).card = (E.filter fun s => O.part s = 0).card) (i j : Fin 3) :
    ∑ s ∈ E.filter (fun s => O.part s = i), (1 - load tri w s) = ∑ s ∈ E.filter (fun s => O.part s = j), (1 - load tri w s) := by
  have h1 (i : Fin 3) : ∑ s ∈ E.filter (fun s => O.part s = i), load tri w s = ∑ e, w e := by
    unfold load
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum]
    by_cases h0 : w e = 0
    · rw [h0, zero_mul]
    · rw [one_per_part (hrow e h0).1 (hrow e h0).2 i, mul_one]
  rw [sum_sub_distrib, sum_sub_distrib, h1, h1]
  simp only [sum_const, nsmul_eq_mul, mul_one, size i, size j]
end

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)}

/-- The number of an object: a copy becomes its position. -/
def pi (u : C → Fin (m+1)) : Md C m → Nm m := Sum.elim (fun c => (0, u c)) (Sum.elim (fun y => (1, y)) fun d => (2, d))

/-- Weights on rows of copies. -/
def wM (w : Nm m × Nm m × Nm m → ℝ) (u : C → Fin (m+1)) (e : Md C m × Md C m × Md C m) : ℝ := w (pi u e.1, pi u e.2.1, pi u e.2.2)

omit [Fintype C] in
theorem pi_row (a y d : Md C m) : (med u).IsRow a y d ↔ (num m).IsRow (pi u a) (pi u y) (pi u d) := by
  have h1 (v : Md C m) : (med u).part v = (num m).part (pi u v) := by rcases v with c | y | d <;> rfl
  have h2 (v : Md C m) : (med u).val v = (num m).val (pi u v) := by rcases v with c | y | d <;> rfl
  unfold Obj.IsRow
  rw [h1, h1, h1, h2, h2, h2]

omit [Fintype C] in
theorem wM_row {w : Nm m × Nm m × Nm m → ℝ} (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) {e : Md C m × Md C m × Md C m}
    (he : wM w u e ≠ 0) : (med u).IsRow e.1 e.2.1 e.2.2 := (pi_row _ _ _).2 (hw _ he)

/-- Sums over rows of copies are sums over labels and copies. -/
theorem sum_wM {w : Nm m × Nm m × Nm m → ℝ} (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (P : Md C m × Md C m × Md C m → Prop) :
    ∑ e, (if P e then wM w u e else 0) = ∑ c : C, ∑ x, if P (rw' u x c) then wM w u (rw' u x c) else 0 := by
  rw [← Fintype.sum_prod_type' (f:=fun c x => if P (rw' u x c) then wM w u (rw' u x c) else 0)]
  symm
  refine sum_of_injOn (fun z : C × Fin (m+1) => rw' u z.2 z.1) (fun z _ z' _ h => ?_) (fun _ _ => mem_coe.2 (mem_univ _)) (fun e _ he => ?_) fun _ _ => rfl
  · have h1 := Prod.ext_iff.1 h
    exact Prod.ext (pc_inj h1.1) (lb_inj (Prod.ext_iff.1 h1.2).1)
  · by_cases h0 : wM w u e = 0
    · rw [h0, ite_self]
    · obtain ⟨x, c, rfl⟩ := row_form (wM_row hw h0)
      exact absurd (mem_image_of_mem (fun z : C × Fin (m+1) => rw' u z.2 z.1) (mem_univ (c, x))) (by simp at he)

end LargeTrees.Rows
