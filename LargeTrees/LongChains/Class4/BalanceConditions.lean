import LargeTrees.LongChains.Rows.MainRowLoads

/-!
# Class 4: the balance conditions hold for the chosen constants

Bounds on the tilt and on the blocks from the constants `Pre4`, used for `GenNum`.
-/

noncomputable section
namespace LargeTrees.LongChains

/-- Small terms of the tilted rows. -/
theorem brk4 {θ x N : ℝ} (t1 : 1/(2*10^14) ≤ θ) (t2 : θ ≤ 1/10^14) (x0 : 2*10^30 ≤ x) (hN : 2*10^16*x ≤ N) : 0 ≤ 66*θ^2 + 34*θ*x/N + 400/x ∧ 66*θ^2 + 34*θ*x/N + 400/x ≤ 71/10^14*θ ∧ 4/x ≤ 2/10^30 ∧ θ^2 ≤ 1/10^14*θ := by
  have t0 : 0 < θ := lt_of_lt_of_le (by norm_num) t1
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) x0
  have Np : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h1 : θ^2 ≤ 1/10^14*θ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right t2 t0.le
  have h2 : 34*θ*x/N ≤ 17/10^16*θ := by
    rw [div_le_iff₀ Np]
    have := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 17/10^16*θ)
    linarith only [this]
  have h3 : 400/x ≤ 2/10^28 := by rw [div_le_iff₀ xp]; linarith only [x0]
  have h4 : 4/x ≤ 2/10^30 := by rw [div_le_iff₀ xp]; linarith only [x0]
  exact ⟨by positivity, by linarith only [h1, h2, h3, t1], h4, h1⟩

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

end LargeTrees.LongChains
