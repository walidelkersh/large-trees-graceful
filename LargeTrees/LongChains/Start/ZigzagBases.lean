import Mathlib

/-!
# Classes 3/4: the zigzag bases

Base `k < 2N-1` puts the even vertices into block `⌊k/2⌋` and the odd ones into block `N-1-⌈k/2⌉`. The signed difference of the two blocks is
`N-1-k`, so it is uniform on `[-(N-1), N-1]`, and every block but the last is used twice by each parity.
-/

open Finset

namespace LargeTrees.LongChains

/-- Block of the even and of the odd vertices at base `k`. -/
def zl (k : ℕ) : ℕ := k/2
def zr (N k : ℕ) : ℕ := N - 1 - (k+1)/2

theorem z_diff {N k : ℕ} (h : k + 1 < 2*N) : zl k < N ∧ zr N k < N ∧ (zr N k : ℤ) - zl k = N - 1 - k := by unfold zl zr; omega

theorem sum_div_two (f : ℕ → ℝ) : ∀ m, ∑ k ∈ range (2*m), f (k/2) = 2 * ∑ i ∈ range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, sum_div_two f m, sum_range_succ, show 2*m/2 = m by omega, show (2*m+1)/2 = m by omega]; ring

/-- **Blocks of the even vertices.** -/
theorem sum_zl {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) : ∑ k ∈ range (2*N-1), f (zl k) = 2 * ∑ i ∈ range N, f i - f (N-1) := by
  rw [← sum_div_two f N]
  conv_rhs => rw [show 2*N = 2*N-1+1 by omega, sum_range_succ, show (2*N-1)/2 = N-1 by omega]
  simp [zl]

/-- **Blocks of the odd vertices.** -/
theorem sum_zr {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) : ∑ k ∈ range (2*N-1), f (zr N k) = 2 * ∑ i ∈ range N, f i - f (N-1) := by
  have h := sum_div_two (fun i => f (N-1-i)) N
  rw [sum_range_reflect f N] at h
  rw [← h]
  conv_rhs => rw [show 2*N = 2*N-1+1 by omega, sum_range_succ', show 0/2 = 0 from rfl, Nat.sub_zero]
  simp [zr]

end LargeTrees.LongChains
