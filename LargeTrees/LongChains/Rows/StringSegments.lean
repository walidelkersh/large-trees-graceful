import LargeTrees.LongChains.Lengths.MainRows

/-!
# Classes 3/4: reference loads of the segment of a string

`zref` mixes the zigzags over all bases. Its labels and lengths are at most `2 (q+15)/((40u-1)b)`; lengths above `16ub` come from the zigzag only and are constant up to the last block.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {q : ℕ} {P₀ P₁ : Law (Fin (20*(u*b)))}

theorem lab_zref (x : ℕ) : labOf (zref hu hb q P₀ P₁) x = ∑ k ∈ range (2*(20*u)-1), 1/(40*u-1) * labZ hu hb q P₀ P₁ k x := mean_mix _
theorem len_zref (d : ℕ) : lenOf (zref hu hb q P₀ P₁) d = ∑ k ∈ range (2*(20*u)-1), 1/(40*u-1) * lenZ hu hb q P₀ P₁ k d := mean_mix _

theorem zl_count (K J : ℕ) : ((range K).filter fun k => zl k = J).card ≤ 2 :=
  (card_le_card (t := Ico (2*J) (2*J+2)) fun k hk => by have := (mem_filter.1 hk).2; unfold zl at this; exact mem_Ico.2 (by omega)).trans (by rw [Nat.card_Ico]; omega)

theorem zr_count {N : ℕ} (hN : 0 < N) (J : ℕ) : ((range (2*N-1)).filter fun k => zr N k = J).card ≤ 2 :=
  (card_le_card (t := Ico (2*(N-1-J)-1) (2*(N-1-J)+1)) fun k hk => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hk; rw [mem_range] at h1; unfold zr at h2; exact mem_Ico.2 (by omega)).trans (by rw [Nat.card_Ico]; omega)

/-- Labels of one zigzag vertex over all bases. -/
theorem bl_sum (r : ℕ) (x : ℕ) : ∑ k ∈ range (2*(20*u)-1), mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) (fun a => ch ((a:ℕ) = x)) ≤ 2/b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have h (k : ℕ) (hk : k ∈ range (2*(20*u)-1)) : mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) (fun a => ch ((a:ℕ) = x)) = ch ((if r % 2 = 0 then zl k else zr (20*u) k) = x/b) / b := by
    have hz := z_diff (N := 20*u) (k := k) (by have := mem_range.1 hk; omega)
    rw [mean_bl hu hb (by split_ifs; exacts [hz.1, hz.2.1]) fun a => ch (a = x), mean_lab hb]
  rw [sum_congr rfl h, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ b0.le
  split_ifs
  · rw [card_ch]; exact_mod_cast zl_count _ _
  · rw [card_ch]; exact_mod_cast zr_count (by omega) _

/-- An edge between a fixed label and a zigzag vertex, over all bases. -/
theorem bl_edge (P : Law (Fin (20*(u*b)))) (r d : ℕ) : ∑ k ∈ range (2*(20*u)-1), mean P (fun a => mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) fun a' => ch (Nat.dist a a' = d)) ≤ 4/b := by
  rw [← mean_sum P (range (2*(20*u)-1)) fun k a => mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) fun a' => ch (Nat.dist a a' = d)]
  refine (mono P (g := fun _ => 4/(b:ℝ)) fun a => ?_).trans_eq (constant _ _)
  have h (k : ℕ) : mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) (fun a' => ch (Nat.dist a a' = d)) ≤
      mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) (fun a' => ch ((a':ℕ) = a+d)) + mean (bl hu hb (if r % 2 = 0 then zl k else zr (20*u) k)) fun a' => ch ((a':ℕ) = a-d) := by
    rw [← RandomTree.Colour.add]
    refine mono _ fun a' => ?_
    by_cases h1 : Nat.dist a a' = d
    · rw [ch_of h1]
      by_cases h2 : (a':ℕ) = a+d
      · rw [ch_of h2]; exact le_add_of_nonneg_right (ch_nn _)
      · rw [ch_of (show (a':ℕ) = a-d by unfold Nat.dist at h1; omega)]; exact le_add_of_nonneg_left (ch_nn _)
    · rw [ch_not h1]; exact add_nonneg (ch_nn _) (ch_nn _)
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (bl_sum hu hb r _) (bl_sum hu hb r _)).trans_eq (by ring)

/-- **Labels of the segment** besides its two fixed ends. -/
theorem ref_lab (x : ℕ) : 0 ≤ labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) - mean P₁ (fun a => ch ((a:ℕ) = x)) ∧
    labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) - mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ 2*(q+12)/((40*u-1)*b) := by
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have w1 : ∑ k ∈ range (2*(20*u)-1), 1/(40*(u:ℝ)-1) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast
    rw [show (2*(20*(u:ℝ))-1) = 40*u-1 by ring, mul_one_div_cancel (by linarith)]
  have e : labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) - mean P₁ (fun a => ch ((a:ℕ) = x)) =
      1/(40*(u:ℝ)-1) * ∑ i : Fin (q+12), ∑ k ∈ range (2*(20*u)-1), mean (bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)) fun a => ch ((a:ℕ) = x) := by
    rw [lab_zref]
    simp only [labZ_eq, mul_add]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, w1, one_mul, one_mul, ← mul_sum, sum_comm]; ring
  have f0 : 0 ≤ 1/(40*(u:ℝ)-1) := one_div_nonneg.2 (by linarith)
  rw [e]
  refine ⟨mul_nonneg f0 (sum_nonneg fun i _ => sum_nonneg fun k _ => mean_nn _ fun _ => ch_nn _), ?_⟩
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => bl_sum hu hb (i.1+1) x).trans_eq (show _ = (2*(q+12):ℝ)/b by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)) f0).trans_eq (by rw [div_mul_div_comm, one_mul])

/-- **Lengths of the segment.** -/
theorem ref_len (d : ℕ) : lenOf (zref hu hb q P₀ P₁) d ≤ 2*(q+15)/((40*u-1)*b) := by
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have f0 : 0 ≤ 1/(40*(u:ℝ)-1) := one_div_nonneg.2 (by linarith)
  rw [len_zref, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (c := 2*((q:ℝ)+15)/b) ?_ f0).trans_eq (by rw [div_mul_div_comm, one_mul])
  simp only [lenZ_eq]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h0 : ∑ k ∈ range (2*(20*u)-1), E0 hu hb P₀ k d ≤ 4/b := bl_edge hu hb P₀ 1 d
  have h1 : ∑ k ∈ range (2*(20*u)-1), E1 hu hb q P₁ k d ≤ 4/b := bl_edge hu hb P₁ (q+12) d
  have h2 := mul_le_mul_of_nonneg_left (sum_Phi hu hb d) (Nat.cast_nonneg (q+11) : (0:ℝ) ≤ (q+11 : ℕ))
  refine (add_le_add (add_le_add h0 h1) h2).trans_eq ?_
  push_cast; ring

/-- Sum over the bases of a function of the block difference. -/
theorem sum_bases {N : ℕ} (hN : 0 < N) (t : ℕ → ℝ) : ∑ k ∈ range (2*N-1), dbl (Nat.dist (N-1) k) * t (Nat.dist (N-1) k) = 2 * ∑ D ∈ range N, t D := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun D => dbl D * t D := ⟨_, rfl⟩
  have e1 : ∑ k ∈ range (2*(M+1)-1), dbl (Nat.dist (M+1-1) k) * t (Nat.dist (M+1-1) k) = ∑ k ∈ range (M+1), g (M-k) + ∑ i ∈ range M, g (i+1) := by
    rw [show 2*(M+1)-1 = (M+1)+M by omega, sum_range_add, hg]
    exact congrArg₂ _ (sum_congr rfl fun k hk => by rw [show Nat.dist (M+1-1) k = M-k by have := mem_range.1 hk; unfold Nat.dist; omega])
      (sum_congr rfl fun i _ => by rw [show Nat.dist (M+1-1) (M+1+i) = i+1 by unfold Nat.dist; omega])
  have e2 : ∑ k ∈ range (M+1), g (M-k) = ∑ D ∈ range (M+1), g D := by
    exact (sum_congr rfl fun k _ => by rw [show M - k = M+1-1-k by omega]).trans (sum_range_reflect g (M+1))
  have g0 : g 0 = 2 * t 0 := by rw [hg]; simp [dbl]
  have g1 (i : ℕ) : g (i+1) = t (i+1) := by rw [hg]; simp [dbl]
  rw [e1, e2, sum_range_succ' g, sum_range_succ' t, g0, sum_congr rfl fun i _ => g1 i]; ring

/-- **Long lengths of the segment.** -/
theorem ref_long (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) {d : ℕ} (hd : 16*(u*b) < d) :
    lenOf (zref hu hb q P₀ P₁) d = itp b (fun D => if D < 20*u then 2*(q+11)/((40*u-1)*b) else 0) d := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have m0 := Nat.mul_pos hu hb
  have z (P : Law (Fin (20*(u*b)))) (hP : ∀ a, P.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (i : ℕ) : mean P (fun a => mean (bl hu hb i) fun a' => ch (Nat.dist a a' = d)) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    by_cases h : P.mass a = 0
    · rw [h, zero_mul]
    · have h1 := hP a h
      beta_reduce
      rw [show mean (bl hu hb i) (fun a' => ch (Nat.dist a a' = d)) = 0 from (congrArg _ (funext fun a' => ch_not (by have := a'.2; unfold Nat.dist; omega))).trans (constant _ _), mul_zero]
  rw [len_zref, ← mul_sum]
  simp only [lenZ_eq]
  rw [sum_congr rfl fun k hk => by
    rw [show E0 hu hb P₀ k d = 0 from z P₀ hP₀ _, show E1 hu hb q P₁ k d = 0 from z P₁ hP₁ _, zero_add, zero_add, Phi_eq hu hb (z_diff (by have := mem_range.1 hk; omega)).1 (z_diff (by have := mem_range.1 hk; omega)).2.1 (by omega),
      show Nat.dist (zl k) (zr (20*u) k) = Nat.dist (20*u-1) k by have := (z_diff (N := 20*u) (k := k) (by have := mem_range.1 hk; omega)); unfold Nat.dist; omega]]
  rw [← mul_sum, ← sum_div, sum_bases (by omega : 0 < 20*u) fun D => (tent b D d : ℝ)]
  have h := tent_itp hb (N := 20*u) (fun D => if D < 20*u then (1:ℝ) else 0) (fun D hD => if_neg (by omega)) d
  rw [sum_congr rfl fun D hD => (by rw [if_pos (mem_range.1 hD), one_mul] : (if D < 20*u then (1:ℝ) else 0) * tent b D d = tent b D d)] at h
  have e : (fun D => if D < 20*u then 2*((q:ℝ)+11)/((40*u-1)*b) else 0) = fun D => 2*((q:ℝ)+11)/(40*u-1) * ((if D < 20*u then (1:ℝ) else 0)/b) := funext fun D => by
    split_ifs
    · rw [div_mul_div_comm, mul_one]
    · rw [zero_div, mul_zero]
  rw [e, itp_mul, ← h]; push_cast; ring

end LargeTrees.LongChains
