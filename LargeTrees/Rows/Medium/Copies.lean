import LargeTrees.Rows.Medium.LengthSpread

/-!
# Copies, and the solid property of the ordinary objects
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {I : Finset (Md C m)} {M g W : ℝ}

/-- At most two labels have a given distance from a centre. -/
theorem two_to_one {A D : Finset (Fin (m+1))} (a : Fin (m+1)) {F : Fin (m+1) → ℝ} (hF : ∀ d, 0 ≤ F d) (h : ∀ y ∈ A, dst y a ∈ D) :
    ∑ y ∈ A, F (dst y a) ≤ 2 * ∑ d ∈ D, F d := by
  have h1 (y) (hy : y ∈ A) : F (dst y a) = ∑ d ∈ D, if dst y a = d then F d else 0 := by
    rw [sum_ite_eq, if_pos (h y hy)]
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun d _ => ?_
  refine le_trans ?_ (sum_dst_le (F:=fun _ => F d) (fun _ => hF d) (fun _ => le_rfl) a d)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ => by split; exact hF d; exact le_rfl).trans (le_of_eq ?_)
  exact sum_congr rfl fun y _ => by split <;> simp

/-- **Copies of one parity.** -/
theorem MFull.copy_spread (h : MFull u I M g W) (hg : 0 < g) (pot : Md C m → ℝ) {K : Finset C} (hK : ∀ c ∈ K, pc c ∈ I)
    (hp : ∀ c ∈ K, ∀ c' ∈ K, (u c).val % 2 = (u c').val % 2) :
    ∑ c ∈ K, ∑ c' ∈ K, |pot (pc c) - pot (pc c')| ≤
      (2 * M * ((m+1 : ℕ) : ℝ) + M^2 * (W + 4 * ((2 * ((m+1 : ℕ) : ℝ) + M * W) / g))) / g^2 * Sg u I pot := by
  set N : ℝ := ((m+1 : ℕ) : ℝ) with hN'
  have hN : 0 < N := by positivity
  set W₂ := (2 * N + M * W) / g with hW₂
  have hS := Sg_nonneg (u:=u) (I:=I) pot
  have hW : 0 ≤ W * Sg u I pot := (h.lab pot ∅ (by simp) (by simp)).trans' (by simp)
  have hW2 : 0 ≤ W₂ * Sg u I pot := (h.len_spread hg pot (D:=∅) (by simp) (by simp)).trans' (by simp)
  let L (c : C) : Finset (Fin (m+1)) := univ.filter fun y => lb y ∈ I ∧ ln (dst y (u c)) ∈ I ∧ y.val % 2 = 0
  let a (c : C) : ℝ := ∑ x, psi u I pot x c
  have ha (c) : 0 ≤ a c := sum_nonneg fun x _ => psi_nonneg _ _ _ _
  have hLN (c) : ((L c).card : ℝ) ≤ N := by
    have := card_le_univ (L c)
    rw [Fintype.card_fin] at this
    rw [hN']; exact_mod_cast this
  have hKM : (K.card : ℝ) ≤ M := (Nat.cast_le.2 (card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, hK c hc⟩)).trans h.copies
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hKM
  have key (c) (hc : c ∈ K) (c') (hc' : c' ∈ K) : g^2 * |pot (pc c) - pot (pc c')| ≤ N * a c + N * a c' + (W * Sg u I pot + 4 * (W₂ * Sg u I pot)) := by
    have h1 : g^2 ≤ ((L c).card : ℝ) * (L c').card := by
      rw [sq]
      exact mul_le_mul (h.cop c (hK c hc) 0 (by norm_num)) (h.cop c' (hK c' hc') 0 (by norm_num)) hg.le (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
    have h2 : ((L c).card : ℝ) * (L c').card * |pot (pc c) - pot (pc c')| = ∑ y ∈ L c, ∑ y' ∈ L c', |pot (pc c) - pot (pc c')| := by
      simp only [sum_const, nsmul_eq_mul]; ring
    rw [h2]
    have h3 : ∑ y ∈ L c, ∑ y' ∈ L c', |pot (pc c) - pot (pc c')| ≤ ∑ y ∈ L c, ∑ y' ∈ L c', (psi u I pot y c + psi u I pot y' c' +
        (|pot (lb y) - pot (lb y')| + |pot (ln (dst y (u c))) - pot (ln (dst y' (u c')))|)) := by
      refine sum_le_sum fun y hy => sum_le_sum fun y' hy' => ?_
      obtain ⟨-, y1, y2, -⟩ := mem_filter.1 hy
      obtain ⟨-, z1, z2, -⟩ := mem_filter.1 hy'
      rw [psi_eq pot (hK c hc) y1 y2, psi_eq pot (hK c' hc') z1 z2]
      have h4 : pot (pc c) - pot (pc c') = ((pot (pc c) + pot (lb y) + pot (ln (dst y (u c)))) - (pot (pc c') + pot (lb y') + pot (ln (dst y' (u c'))))) -
        ((pot (lb y) - pot (lb y')) + (pot (ln (dst y (u c))) - pot (ln (dst y' (u c'))))) := by ring
      rw [h4]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_add _ _))
    refine h3.trans ?_
    simp only [sum_add_distrib]
    have b1 : ∑ y ∈ L c, ∑ y' ∈ L c', psi u I pot y c ≤ N * a c := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      exact mul_le_mul (hLN c') (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => psi_nonneg _ _ _ _)
        (sum_nonneg fun _ _ => psi_nonneg _ _ _ _) hN.le
    have b2 : ∑ y ∈ L c, ∑ y' ∈ L c', psi u I pot y' c' ≤ N * a c' := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul (hLN c) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => psi_nonneg _ _ _ _)
        (sum_nonneg fun _ _ => psi_nonneg _ _ _ _) hN.le
    let A : Finset (Fin (m+1)) := univ.filter fun y => lb y ∈ I ∧ y.val % 2 = 0
    have hLA (c) : L c ⊆ A := fun y hy => by
      obtain ⟨-, y1, -, y3⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_univ _, y1, y3⟩
    have b3 : ∑ y ∈ L c, ∑ y' ∈ L c', |pot (lb y) - pot (lb y')| ≤ W * Sg u I pot :=
      ((sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg (hLA c') fun _ _ _ => abs_nonneg _).trans
        (sum_le_sum_of_subset_of_nonneg (hLA c) fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans
        (h.lab pot A (fun s hs => (mem_filter.1 hs).2.1) fun s hs t ht => (mem_filter.1 hs).2.2.trans (mem_filter.1 ht).2.2.symm)
    let D : Finset (Fin (m+1)) := univ.filter fun d => ln d ∈ I ∧ d.val % 2 = (u c).val % 2
    have hLD (c₁) (hp1 : (u c₁).val % 2 = (u c).val % 2) : ∀ y ∈ L c₁, dst y (u c₁) ∈ D := fun y hy => by
      obtain ⟨-, -, y2, y3⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_univ _, y2, ?_⟩
      simp only [dst]
      omega
    have b4 : ∑ y ∈ L c, ∑ y' ∈ L c', |pot (ln (dst y (u c))) - pot (ln (dst y' (u c')))| ≤ 4 * (W₂ * Sg u I pot) := by
      calc _ ≤ ∑ y ∈ L c, 2 * ∑ d' ∈ D, |pot (ln (dst y (u c))) - pot (ln d')| := sum_le_sum fun y _ =>
            two_to_one (u c') (F:=fun d' => |pot (ln (dst y (u c))) - pot (ln d')|) (fun _ => abs_nonneg _) (hLD c' (hp c' hc' c hc))
        _ ≤ 2 * ∑ d ∈ D, 2 * ∑ d' ∈ D, |pot (ln d) - pot (ln d')| :=
            two_to_one (u c) (F:=fun d => 2 * ∑ d' ∈ D, |pot (ln d) - pot (ln d')|) (fun _ => mul_nonneg zero_le_two (sum_nonneg fun _ _ => abs_nonneg _)) (hLD c rfl)
        _ = 4 * ∑ d ∈ D, ∑ d' ∈ D, |pot (ln d) - pot (ln d')| := by rw [← mul_sum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.len_spread hg pot (fun d hd => (mem_filter.1 hd).2.1)
            fun d hd d' hd' => (mem_filter.1 hd).2.2.trans (mem_filter.1 hd').2.2.symm) (by norm_num)
    linarith only [b1, b2, b3, b4]
  have hsum : ∑ c ∈ K, a c ≤ Sg u I pot :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ K) fun c _ _ => ha c).trans (sum_psi I pot)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_sum]
  calc _ = ∑ c ∈ K, ∑ c' ∈ K, g^2 * |pot (pc c) - pot (pc c')| := sum_congr rfl fun _ _ => mul_sum _ _ _
    _ ≤ ∑ c ∈ K, ∑ c' ∈ K, (N * a c + N * a c' + (W * Sg u I pot + 4 * (W₂ * Sg u I pot))) := sum_le_sum fun c hc => sum_le_sum fun c' hc' => key c hc c' hc'
    _ = 2 * K.card * N * ∑ c ∈ K, a c + (K.card : ℝ)^2 * (W * Sg u I pot + 4 * (W₂ * Sg u I pot)) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    _ ≤ 2 * M * N * Sg u I pot + M^2 * (W * Sg u I pot + 4 * (W₂ * Sg u I pot)) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM zero_le_two) hN.le) hsum (sum_nonneg fun c _ => ha c) (by positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKM 2) (by positivity))
    _ = _ := by ring

omit [Fintype C] in
/-- Every row is a label with a centre. -/
theorem row_form {e : Md C m × Md C m × Md C m} (h : (med u).IsRow e.1 e.2.1 e.2.2) : ∃ x c, e = rw' u x c := by
  obtain ⟨a, y, d⟩ := e
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases a with c | a | a
  · rcases y with y | y | y
    · simp [med] at h1
    · rcases d with d | d | d
      · simp [med] at h2
      · simp [med] at h2
      · refine ⟨y, c, Prod.ext rfl (Prod.ext rfl ?_)⟩
        show ln d = ln (dst y (u c))
        congr 1
        exact Fin.ext h3.symm
    · simp [med] at h1
  · simp [med] at h0
  · simp [med] at h0

end LargeTrees.Rows
