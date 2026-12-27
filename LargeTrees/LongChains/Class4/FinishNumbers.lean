import LargeTrees.LongChains.Constants.ScaleFunctions

/-!
# Class 4: the finish for the chosen constants

Sums over the scales of the paths and contacts, used for `SideNum`.
-/

noncomputable section
namespace LargeTrees.LongChains

open Finset

/-- Errors of all scales together. -/
theorem sum_sc {j₀ mJ U yc : ℕ} {εe εD : ℝ} (e1 : εe ≤ 1) (d0 : 0 ≤ εD) :
    ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)) ≤ mJ*(3 + yc + 2^j₀*U : ℕ) + εD*(2^mJ*U : ℕ) := by
  have h1 : ∀ j : Fin mJ, (if j.1 < j₀ then εe else εD)*((2^j.1*U : ℕ):ℝ) + (3 + yc : ℕ) ≤ ((3 + yc + 2^j₀*U : ℕ):ℝ) + εD*(2^j.1*U : ℕ) := fun j => by
    have h0 : (0:ℝ) ≤ ((2^j.1*U : ℕ):ℝ) := Nat.cast_nonneg _
    have h3 := mul_nonneg d0 h0
    split_ifs with h
    · have h2 : ((2^j.1*U : ℕ):ℝ) ≤ ((2^j₀*U : ℕ):ℝ) := Nat.cast_le.2 (pwm h.le)
      have h4 := mul_le_mul_of_nonneg_right e1 h0
      rw [Nat.cast_add (3+yc)]; linarith only [h2, h3, h4]
    · rw [Nat.cast_add (3+yc)]; linarith only [(Nat.cast_nonneg _ : (0:ℝ) ≤ ((2^j₀*U : ℕ):ℝ))]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => 2^j*U) mJ, ← sum_mul]
  have h2 : (∑ i ∈ range mJ, 2^i) ≤ 2^mJ := by
    have : ∀ k, (∑ i ∈ range k, 2^i) + 1 = 2^k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum_range_succ, pow_succ]; omega
    have := this mJ; omega
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.mul_le_mul_right U h2)) d0) _

end LargeTrees.LongChains
