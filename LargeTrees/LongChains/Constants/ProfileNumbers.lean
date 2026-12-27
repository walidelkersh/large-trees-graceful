import LargeTrees.LongChains.Rows.EndProfile

/-!
# Classes 3/4: the profile in numbers

`uw k = 1 - rawW k` is the share of the bundles at the base `k`. **`uw_sum`**: only `2 X₁ + 3` bases have one; **`tw_bounds`**: total weight; **`prof_label`**, **`prof_length`**: the profile of the scales that reach a label or a length is at most
`uw + ω₁`, `ω₁ = log C / log (X₁/X₀)`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {N : ℕ} {X₀ X₁ : ℝ}

def uw (N : ℕ) (X₀ X₁ : ℝ) (k : ℕ) : ℝ := 1 - rawW N X₀ X₁ k
/-- Total weight. -/
def tw (N : ℕ) (X₀ X₁ : ℝ) : ℝ := ∑ i ∈ range (2*N-1), rawW N X₀ X₁ i

theorem uw_nn (k : ℕ) : 0 ≤ uw N X₀ X₁ k := sub_nonneg.2 rawW_le_one
theorem uw_le (k : ℕ) : uw N X₀ X₁ k ≤ 1 := by unfold uw; linarith [rawW_nn (N := N) (k := k) (X₀ := X₀) (X₁ := X₁)]
theorem uw_eq {k : ℕ} (hk : k ≤ 2*N-2) : uw N X₀ X₁ k = prof X₀ X₁ ((dep N k : ℝ)+1) := by unfold uw; rw [rawW_of_le hk]; ring
theorem baseW_uw (k : ℕ) : baseW N X₀ X₁ k = (1 - uw N X₀ X₁ k) / tw N X₀ X₁ := by unfold baseW uw tw; rw [sub_sub_cancel]

theorem uw_zero (h0 : 0 < X₀) (h1 : X₀ < X₁) {k : ℕ} (hk : k ≤ 2*N-2) (h : X₁ ≤ (dep N k : ℝ)+1) : uw N X₀ X₁ k = 0 := by rw [uw_eq hk, prof_zero h0 h1 h]

theorem uw_sum (h0 : 0 < X₀) (h1 : X₀ < X₁) (hN : 1 ≤ N) : ∑ k ∈ range (2*N), uw N X₀ X₁ k ≤ 2*X₁ + 3 := by
  have X0 : 0 ≤ X₁ := (h0.trans h1).le
  have h2 : ∀ k ∈ range (2*N), uw N X₀ X₁ k ≤ if k < ⌊X₁⌋₊ + 1 ∨ 2*N - 1 - k < ⌊X₁⌋₊ + 1 then 1 else 0 := fun k hk => by
    split_ifs with h
    · exact uw_le k
    · push_neg at h
      rw [mem_range] at hk
      refine (uw_zero h0 h1 (by omega) ?_).le
      have h3 := Nat.lt_floor_add_one X₁
      have h4 : ⌊X₁⌋₊ + 1 ≤ dep N k + 1 := by unfold dep; omega
      have h5 : ((⌊X₁⌋₊ + 1 : ℕ) : ℝ) ≤ ((dep N k + 1 : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5; linarith
  refine (sum_le_sum h2).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h3 : ((range (2*N)).filter fun k => k < ⌊X₁⌋₊ + 1 ∨ 2*N - 1 - k < ⌊X₁⌋₊ + 1).card ≤ 2*(⌊X₁⌋₊ + 1) := by
    refine (card_le_card (t := range (⌊X₁⌋₊ + 1) ∪ Ico (2*N - (⌊X₁⌋₊+1)) (2*N)) fun k hk => ?_).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
    have := mem_filter.1 hk; have h4 := mem_range.1 this.1
    rw [mem_union, mem_range, mem_Ico]; omega
  have h4 := Nat.floor_le X0
  have h5 : (((range (2*N)).filter fun k => k < ⌊X₁⌋₊ + 1 ∨ 2*N - 1 - k < ⌊X₁⌋₊ + 1).card : ℝ) ≤ ((2*(⌊X₁⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h5; linarith

theorem uw_top (hN : 1 ≤ N) : uw N X₀ X₁ (2*N-1) = 1 := by unfold uw rawW; rw [if_neg (by omega), sub_zero]

theorem tw_eq (hN : 1 ≤ N) : tw N X₀ X₁ = 2*N - ∑ k ∈ range (2*N), uw N X₀ X₁ k := by
  have e : ∑ k ∈ range (2*N), uw N X₀ X₁ k = ∑ k ∈ range (2*N-1), uw N X₀ X₁ k + 1 := by
    rw [show 2*N = (2*N-1)+1 by omega, sum_range_succ, Nat.add_sub_cancel, uw_top hN]
  rw [e]; unfold tw uw
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring

theorem tw_bounds (h0 : 0 < X₀) (h1 : X₀ < X₁) (hN : 1 ≤ N) : 2*N - (2*X₁ + 3) ≤ tw N X₀ X₁ ∧ tw N X₀ X₁ ≤ 2*N - 1 := by
  rw [tw_eq hN]
  refine ⟨by linarith [uw_sum h0 h1 hN], sub_le_sub_left ?_ _⟩
  rw [← uw_top (N := N) (X₀ := X₀) (X₁ := X₁) hN]
  exact single_le_sum (f := uw N X₀ X₁) (fun k _ => uw_nn k) (mem_range.2 (by omega))

/-- Two depths that differ by a bounded factor have nearly the same profile. -/
theorem prof_cmp (h0 : 0 < X₀) (h1 : X₀ < X₁) {C x y : ℝ} (hC : 1 ≤ C) (hx : 0 < x) (hy : 0 < y) (h : y ≤ C*x) : prof X₀ X₁ x ≤ prof X₀ X₁ y + Real.log C / Real.log (X₁/X₀) := by
  have l0 : 0 ≤ Real.log C / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg hC) (Real.log_pos ((one_lt_div h0).2 h1)).le
  rcases le_total y x with h2 | h2
  · linarith [prof_anti h0 h1 hy h2]
  · linarith [prof_slow h0 h1 hx h2 h]

variable {b T H A : ℕ}

/-- **Labels.** `δ`: distance of the label `T+(jb+r)` from the nearer end. -/
theorem prof_label (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hA : 1 ≤ A) (hT : b ≤ T) (hH : N*b + 2*T = H) {j r : ℕ} (hj : j < N) (hr : r < b) {i : ℕ} (hi : i ≤ 1) :
    prof X₀ X₁ ((min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ) / (3*A*b)) ≤ uw N X₀ X₁ (2*j+i) + Real.log (6*A) / Real.log (X₁/X₀) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have l0 : 0 ≤ Real.log (6*A) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div h0).2 h1)).le
  by_cases ht : 2*j+i ≤ 2*N-2
  swap
  · have : uw N X₀ X₁ (2*j+i) = 1 := by unfold uw rawW; rw [if_neg ht, sub_zero]
    rw [this]; linarith [prof_le (X₀ := X₀) (X₁ := X₁) (x := (min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ) / (3*A*b))]
  rw [uw_eq ht]
  have hd : (dep N (2*j+i) + 1)*b ≤ 2*min (T+(j*b+r)) (H-1-(T+(j*b+r))) := by
    have e1 : dep N (2*j+i) + 1 ≤ 2*(j+1) := by unfold dep; omega
    have e2 : dep N (2*j+i) + 1 ≤ 2*(N-1-j) + 1 := by unfold dep; omega
    have m1 := Nat.mul_le_mul_right b e1
    have m2 := Nat.mul_le_mul_right b e2
    have e3 : 2*(j+1)*b = 2*(j*b) + 2*b := by ring
    have e4 : (2*(N-1-j)+1)*b = 2*((N-1-j)*b) + b := by ring
    have e5 : N*b = j*b + b + (N-1-j)*b := by rw [← Nat.succ_mul, ← add_mul]; congr 1; omega
    rcases min_choice (T+(j*b+r)) (H-1-(T+(j*b+r))) with h | h <;> rw [h] <;> omega
  have hd' : ((dep N (2*j+i) : ℝ) + 1)*b ≤ 2*(min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ) := by exact_mod_cast hd
  have p0 : (0:ℝ) < (min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ) := by
    have : (0:ℝ) < ((dep N (2*j+i) : ℝ) + 1)*b := by positivity
    linarith
  refine prof_cmp h0 h1 (by linarith) (by positivity) (by positivity) ?_
  rw [show 6*(A:ℝ)*(((min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ) : ℝ)/(3*A*b)) = 2*(min (T+(j*b+r)) (H-1-(T+(j*b+r))) : ℕ)/b by field_simp; ring, le_div_iff₀ b0]
  exact hd'

/-- **Lengths** with deficit at least `h₀`, near the block difference `D`. -/
theorem prof_length (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hA : 1 ≤ A) {D : ℕ} (hD : D < N) {h₀ : ℕ} (hh : (N-D)*b ≤ h₀) :
    prof X₀ X₁ ((h₀:ℝ)/(6*A*b)) ≤ uw N X₀ X₁ (N-1-D) + Real.log (6*A) / Real.log (X₁/X₀) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  rw [uw_eq (by omega)]
  have e : dep N (N-1-D) + 1 = N-D := by unfold dep; omega
  have hd : ((dep N (N-1-D) : ℝ) + 1)*b ≤ h₀ := by exact_mod_cast (by rw [e]; exact hh : (dep N (N-1-D) + 1)*b ≤ h₀)
  have p0 : (0:ℝ) < h₀ := lt_of_lt_of_le (by positivity) hd
  refine prof_cmp h0 h1 (by linarith) (by positivity) (by positivity) ?_
  rw [show 6*(A:ℝ)*((h₀:ℝ)/(6*A*b)) = h₀/b by field_simp; ring, le_div_iff₀ b0]
  exact hd

end LargeTrees.LongChains
