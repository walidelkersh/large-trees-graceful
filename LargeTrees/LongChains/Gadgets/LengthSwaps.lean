import Mathlib

/-!
# Classes 3/4: swaps that move lengths and keep labels

`(a,y),(a',y') → (a,y'),(a',y)` with `a' = a+t`, `y = a+D'` and `y'` symmetric about the midpoint of `a` and `a'` keeps all labels
and moves one length from `D'` to `D'-t`. `swap_corr`: every small correction `v` of the lengths `≤ 16n` with sum zero is the effect of a
small signed weight on quadruples of labels below `20n`.
-/

open Finset

namespace LargeTrees.LongChains

/-- Labels `a, y, a', y'`. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

namespace Swap

/-- Parameters: lengths `D < D' ≤ 16n`, the label `a`, the offset `s` of the free label. -/
def I (n : ℕ) : Finset Quad := (range (16*n+1) ×ˢ range (16*n+1) ×ˢ range (2*n) ×ˢ range (18*n+1)).filter fun i => i.1 < i.2.1 ∧ n ≤ i.2.2.1 ∧ i.2.2.2 ≤ i.2.1 - i.1 + 2*n

theorem mem_I {n D D' a s : ℕ} : (D, D', a, s) ∈ I n ↔ D < D' ∧ D' ≤ 16*n ∧ n ≤ a ∧ a < 2*n ∧ s ≤ D' - D + 2*n := by
  simp only [I, mem_filter, mem_product, mem_range]; omega

/-- After the swap. -/
def A (n : ℕ) (i : Quad) : Quad := (i.2.2.1, i.2.2.1 - n + i.2.2.2, i.2.2.1 + (i.2.1 - i.1), i.2.2.1 + i.2.1)
/-- Before the swap. -/
def B (n : ℕ) (i : Quad) : Quad := (i.2.2.1, i.2.2.1 + i.2.1, i.2.2.1 + (i.2.1 - i.1), i.2.2.1 - n + i.2.2.2)

noncomputable def w (n : ℕ) (v : ℕ → ℝ) (i : Quad) : ℝ := (v i.1 - v i.2.1) / ((16*n+1) * n * ((i.2.1 - i.1 : ℕ) + 2*n + 1))

noncomputable def g (n : ℕ) (v : ℕ → ℝ) (x : Quad) : ℝ := ∑ i ∈ I n, w n v i * ((if A n i = x then 1 else 0) - if B n i = x then 1 else 0)

/-- Labels below `20n`. -/
def box (n : ℕ) : Finset Quad := range (20*n) ×ˢ range (20*n) ×ˢ range (20*n) ×ˢ range (20*n)

theorem A_mem {n : ℕ} {i : Quad} (h : i ∈ I n) : A n i ∈ box n := by
  obtain ⟨D, D', a, s⟩ := i
  have := mem_I.1 h
  simp only [A, box, mem_product, mem_range]; omega

theorem B_mem {n : ℕ} {i : Quad} (h : i ∈ I n) : B n i ∈ box n := by
  obtain ⟨D, D', a, s⟩ := i
  have := mem_I.1 h
  simp only [B, box, mem_product, mem_range]; omega

theorem A_inj {n : ℕ} : Set.InjOn (A n) (I n) := by
  rintro ⟨D, D', a, s⟩ h ⟨E, E', b, t⟩ h' e
  have h1 := mem_I.1 (mem_coe.1 h); have h2 := mem_I.1 (mem_coe.1 h')
  simp only [A, Prod.mk.injEq] at e ⊢; omega

theorem B_inj {n : ℕ} : Set.InjOn (B n) (I n) := by
  rintro ⟨D, D', a, s⟩ h ⟨E, E', b, t⟩ h' e
  have h1 := mem_I.1 (mem_coe.1 h); have h2 := mem_I.1 (mem_coe.1 h')
  simp only [B, Prod.mk.injEq] at e ⊢; omega

/-- Testing the signed weight with a function of the quadruple. -/
theorem sum_g (n : ℕ) (v : ℕ → ℝ) (F : Quad → ℝ) : ∑ x ∈ box n, g n v x * F x = ∑ i ∈ I n, w n v i * (F (A n i) - F (B n i)) := by
  simp only [g, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc, ← mul_sum, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, if_pos (A_mem hi), if_pos (B_mem hi)]

theorem abs_w {n : ℕ} (hn : 1 ≤ n) {v : ℕ → ℝ} {ε : ℝ} (hv : ∀ D, |v D| ≤ ε) (i : Quad) : |w n v i| ≤ ε / (16*n^3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |v i.1 - v i.2.1| ≤ 2*ε := (abs_sub _ _).trans (by linarith [hv i.1, hv i.2.1])
  have h2 : (32:ℝ)*n^3 ≤ (16*n+1) * n * ((i.2.1 - i.1 : ℕ) + 2*n + 1) := by
    have h3 : (0:ℝ) ≤ (i.2.1 - i.1 : ℕ) := Nat.cast_nonneg _
    have h4 : (16*n)*n*(2*n) ≤ (16*n+1) * n * (((i.2.1 - i.1 : ℕ):ℝ) + 2*n + 1) := by gcongr <;> linarith
    linarith [h4]
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hv 0)
  rw [w, abs_div, abs_of_pos (by positivity : (0:ℝ) < (16*n+1) * n * ((i.2.1 - i.1 : ℕ) + 2*n + 1)), div_le_div_iff₀ (by positivity) (by positivity)]
  calc |v i.1 - v i.2.1| * (16*n^3) ≤ 2*ε * (16*n^3) := by gcongr
    _ = ε * (32*n^3) := by ring
    _ ≤ _ := by gcongr

theorem abs_g {n : ℕ} (hn : 1 ≤ n) {v : ℕ → ℝ} {ε : ℝ} (hv : ∀ D, |v D| ≤ ε) (x : Quad) : |g n v x| ≤ ε / (8*n^3) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hv 0)
  have key : ∀ T : Quad → Quad, Set.InjOn T (I n) → ∑ i ∈ I n, |w n v i| * (if T i = x then 1 else 0) ≤ ε / (16*n^3) := by
    intro T hT
    have h1 : ((I n).filter fun i => T i = x).card ≤ 1 := card_le_one.2 fun i hi j hj => by
      rw [mem_filter] at hi hj; exact hT hi.1 hj.1 (hi.2.trans hj.2.symm)
    calc ∑ i ∈ I n, |w n v i| * (if T i = x then 1 else 0) = ∑ i ∈ (I n).filter fun i => T i = x, |w n v i| := by
          rw [sum_filter]; exact sum_congr rfl fun i _ => by split <;> simp
      _ ≤ ((I n).filter fun i => T i = x).card • (ε / (16*n^3)) := sum_le_card_nsmul _ _ _ fun i _ => abs_w hn hv i
      _ ≤ 1 * (ε / (16*n^3)) := by rw [nsmul_eq_mul]; gcongr; exact_mod_cast h1
      _ = _ := one_mul _
  calc |g n v x| ≤ ∑ i ∈ I n, |w n v i * ((if A n i = x then 1 else 0) - if B n i = x then 1 else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I n, (|w n v i| * (if A n i = x then 1 else 0) + |w n v i| * (if B n i = x then 1 else 0)) := sum_le_sum fun i _ => by
        rw [abs_mul, ← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        split <;> split <;> norm_num
    _ ≤ ε / (16*n^3) + ε / (16*n^3) := by rw [sum_add_distrib]; exact add_le_add (key _ A_inj) (key _ B_inj)
    _ = _ := by ring

/-- Sum over the parameters: the offset last. -/
theorem sum_I (n : ℕ) (F : Quad → ℝ) : ∑ i ∈ I n, F i =
    ∑ D ∈ range (16*n+1), ∑ D' ∈ range (16*n+1), if D < D' then ∑ a ∈ Ico n (2*n), ∑ s ∈ range (D' - D + 2*n + 1), F (D, D', a, s) else 0 := by
  rw [I, sum_filter, sum_product]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun D' hD' => ?_
  rw [mem_range] at hD'
  split
  case isFalse h => exact sum_eq_zero fun x _ => if_neg fun hx => h hx.1
  case isTrue h =>
    have h2 : Ico n (2*n) ⊆ range (2*n) := fun a ha => by simp only [mem_Ico, mem_range] at ha ⊢; omega
    rw [sum_product, ← sum_subset h2 fun a ha hna => sum_eq_zero fun s _ => if_neg fun hx => hna (mem_Ico.2 ⟨hx.2.1, mem_range.1 ha⟩)]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Ico] at ha
    rw [← sum_filter]
    exact sum_congr (by ext s; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl

/-- **Swap correction.** -/
theorem _root_.LargeTrees.LongChains.swap_corr {n : ℕ} (hn : 1 ≤ n) {v : ℕ → ℝ} {ε : ℝ} (hv : ∀ D, |v D| ≤ ε) (h0 : ∑ D ∈ range (16*n+1), v D = 0) :
    ∃ g : Quad → ℝ, (∀ x, |g x| ≤ ε / (8*n^3)) ∧ (∀ φ : ℕ → ℝ, ∑ x ∈ box n, g x * φ x.1 = 0) ∧ (∀ φ : ℕ → ℝ, ∑ x ∈ box n, g x * φ x.2.2.1 = 0) ∧
      (∀ φ : ℕ → ℝ, ∑ x ∈ box n, g x * (φ x.2.1 + φ x.2.2.2) = 0) ∧
      ∀ φ : ℕ → ℝ, ∑ x ∈ box n, g x * (φ (Nat.dist x.1 x.2.1) + φ (Nat.dist x.2.2.1 x.2.2.2)) = ∑ D ∈ range (16*n+1), v D * φ D := by
  refine ⟨g n v, abs_g hn hv, fun φ => ?_, fun φ => ?_, fun φ => ?_, fun φ => ?_⟩
  · rw [sum_g n v fun x => φ x.1]; exact sum_eq_zero fun i _ => by simp [A, B]
  · rw [sum_g n v fun x => φ x.2.2.1]; exact sum_eq_zero fun i _ => by simp [A, B]
  · rw [sum_g n v fun x => φ x.2.1 + φ x.2.2.2]; exact sum_eq_zero fun i _ => by simp only [A, B]; ring
  · rw [sum_g n v fun x => φ (Nat.dist x.1 x.2.1) + φ (Nat.dist x.2.2.1 x.2.2.2), sum_I]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have key : ∀ D ∈ range (16*n+1), ∀ D' ∈ range (16*n+1), D < D' → ∑ a ∈ Ico n (2*n), ∑ s ∈ range (D' - D + 2*n + 1),
        w n v (D, D', a, s) * ((φ (Nat.dist (A n (D, D', a, s)).1 (A n (D, D', a, s)).2.1) + φ (Nat.dist (A n (D, D', a, s)).2.2.1 (A n (D, D', a, s)).2.2.2)) -
          (φ (Nat.dist (B n (D, D', a, s)).1 (B n (D, D', a, s)).2.1) + φ (Nat.dist (B n (D, D', a, s)).2.2.1 (B n (D, D', a, s)).2.2.2))) =
        (v D - v D') / (16*n+1) * (φ D - φ D') := by
      intro D _ D' _ hlt
      obtain ⟨t, ht⟩ : ∃ t, t = D' - D := ⟨_, rfl⟩
      have h1 : ∀ a ∈ Ico n (2*n), ∑ s ∈ range (D' - D + 2*n + 1),
          w n v (D, D', a, s) * ((φ (Nat.dist (A n (D, D', a, s)).1 (A n (D, D', a, s)).2.1) + φ (Nat.dist (A n (D, D', a, s)).2.2.1 (A n (D, D', a, s)).2.2.2)) -
            (φ (Nat.dist (B n (D, D', a, s)).1 (B n (D, D', a, s)).2.1) + φ (Nat.dist (B n (D, D', a, s)).2.2.1 (B n (D, D', a, s)).2.2.2))) =
          (v D - v D') / ((16*n+1) * n) * (φ D - φ D') := by
        intro a ha
        rw [mem_Ico] at ha
        have e1 : ∀ s ∈ range (t + 2*n + 1), w n v (D, D', a, s) * ((φ (Nat.dist (A n (D, D', a, s)).1 (A n (D, D', a, s)).2.1) + φ (Nat.dist (A n (D, D', a, s)).2.2.1 (A n (D, D', a, s)).2.2.2)) -
            (φ (Nat.dist (B n (D, D', a, s)).1 (B n (D, D', a, s)).2.1) + φ (Nat.dist (B n (D, D', a, s)).2.2.1 (B n (D, D', a, s)).2.2.2))) =
            (v D - v D') / ((16*n+1) * n * (t + 2*n + 1)) * ((φ D - φ D') + (φ (Nat.dist n s) - φ (Nat.dist (t+n) s))) := by
          intro s _
          have d1 : Nat.dist a (a - n + s) = Nat.dist n s := by unfold Nat.dist; omega
          have d2 : Nat.dist (a + t) (a + D') = D := by unfold Nat.dist; omega
          have d3 : Nat.dist a (a + D') = D' := by unfold Nat.dist; omega
          have d4 : Nat.dist (a + t) (a - n + s) = Nat.dist (t+n) s := by unfold Nat.dist; omega
          simp only [A, B, w, ← ht, d1, d2, d3, d4]; ring
        have e2 : ∑ s ∈ range (t + 2*n + 1), φ (Nat.dist n s) = ∑ s ∈ range (t + 2*n + 1), φ (Nat.dist (t+n) s) := by
          rw [← sum_range_reflect]
          refine sum_congr rfl fun s hs => ?_
          rw [mem_range] at hs
          congr 1; unfold Nat.dist; omega
        rw [← ht, sum_congr rfl e1, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, e2, sub_self, add_zero, sum_const, sum_const, card_range, nsmul_eq_mul]
        have : (0:ℝ) < t + 2*n + 1 := by positivity
        push_cast; field_simp; ring
      rw [sum_congr rfl h1, sum_const, Nat.card_Ico, nsmul_eq_mul, show 2*n - n = n by omega]
      field_simp; ring
    rw [sum_congr rfl fun D hD => sum_congr rfl fun D' hD' => (if_congr Iff.rfl rfl rfl : _ = if D < D' then _ else (0:ℝ))]
    have h2 : ∀ D ∈ range (16*n+1), ∀ D' ∈ range (16*n+1), (if D < D' then ∑ a ∈ Ico n (2*n), ∑ s ∈ range (D' - D + 2*n + 1),
        w n v (D, D', a, s) * ((φ (Nat.dist (A n (D, D', a, s)).1 (A n (D, D', a, s)).2.1) + φ (Nat.dist (A n (D, D', a, s)).2.2.1 (A n (D, D', a, s)).2.2.2)) -
          (φ (Nat.dist (B n (D, D', a, s)).1 (B n (D, D', a, s)).2.1) + φ (Nat.dist (B n (D, D', a, s)).2.2.1 (B n (D, D', a, s)).2.2.2))) else 0) =
        if D < D' then (v D - v D') / (16*n+1) * (φ D - φ D') else 0 := by
      intro D hD D' hD'; split
      case isTrue h => exact key D hD D' hD' h
      case isFalse h => rfl
    rw [sum_congr rfl fun D hD => sum_congr rfl fun D' hD' => h2 D hD D' hD']
    -- symmetrize
    have h3 : ∀ f : ℕ → ℕ → ℝ, (∀ D D', f D D' = f D' D) → (∀ D, f D D = 0) →
        2 * ∑ D ∈ range (16*n+1), ∑ D' ∈ range (16*n+1), (if D < D' then f D D' else 0) = ∑ D ∈ range (16*n+1), ∑ D' ∈ range (16*n+1), f D D' := by
      intro f hs hd
      rw [two_mul]; nth_rw 2 [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun D _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun D' _ => ?_
      rcases lt_trichotomy D D' with h | h | h
      · rw [if_pos h, if_neg (by omega), add_zero]
      · subst h; simp [hd]
      · rw [if_neg (by omega), if_pos h, zero_add, hs]
    have h4 := h3 (fun D D' => (v D - v D') / (16*n+1) * (φ D - φ D')) (fun D D' => by ring) (fun D => by ring)
    have h5 : ∑ D ∈ range (16*n+1), ∑ D' ∈ range (16*n+1), (v D - v D') / (16*n+1) * (φ D - φ D') = 2 * ∑ D ∈ range (16*n+1), v D * φ D := by
      have h6 : ∀ D ∈ range (16*n+1), ∑ D' ∈ range (16*n+1), (v D - v D') / (16*(n:ℝ)+1) * (φ D - φ D') =
          v D * φ D + ((∑ D' ∈ range (16*n+1), v D' * φ D') - v D * ∑ D' ∈ range (16*n+1), φ D') / (16*n+1) := by
        intro D _
        have h7 : ∀ D' ∈ range (16*n+1), (v D - v D') / (16*(n:ℝ)+1) * (φ D - φ D') = (v D * φ D - v D * φ D' - φ D * v D' + v D' * φ D') / (16*n+1) := fun D' _ => by ring
        have h9 : ∑ D' ∈ range (16*n+1), φ D * v D' = 0 := by rw [← mul_sum, h0, mul_zero]
        have h10 : ∑ D' ∈ range (16*n+1), v D * φ D' = v D * ∑ D' ∈ range (16*n+1), φ D' := (mul_sum _ _ _).symm
        rw [sum_congr rfl h7, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h9, h10, sum_const, card_range, nsmul_eq_mul]
        have : (0:ℝ) < 16*n+1 := by positivity
        push_cast; field_simp; ring
      have h8 : ∑ D ∈ range (16*n+1), v D * ∑ D' ∈ range (16*n+1), φ D' = 0 := by rw [← sum_mul, h0, zero_mul]
      rw [sum_congr rfl h6, sum_add_distrib, ← sum_div, sum_sub_distrib, h8, sum_const, card_range, nsmul_eq_mul]
      have : (0:ℝ) < 16*n+1 := by positivity
      push_cast; field_simp; ring
    linarith [h4, h5]

end Swap

end LargeTrees.LongChains
