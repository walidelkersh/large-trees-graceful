import LargeTrees.ManyLeaves.Anchor.Terminal

/-!
# Anchor, module 5: terminal forests

A whole forest `W` below labelled level-0 tops is labelled by applying `Good.children` to each
parent in increasing order. A vertex of remaining depth `j` keeps label `≥ need h X j`, divisible
by `2 ^ j`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ}

/-- Size a forest top of remaining depth `j` needs. -/
def need (h X j : ℕ) : ℤ := 6 ^ j * ((ncon h 2 X : ℤ) + 4)

theorem need_succ (h X j : ℕ) : need h X (j + 1) = 6 * need h X j := by
  unfold need; ring

theorem need_nonneg (h X j : ℕ) : 0 ≤ need h X j := by
  unfold need; positivity

theorem big_le_need (h e A X : ℕ) (hA : A ≤ X) :
    3 * (2 ^ e * ((ncon h 2 A : ℤ) + 2) + 2) ≤ need h X (e + 1) := by
  have h1 : (ncon h 2 A : ℤ) ≤ ncon h 2 X := by exact_mod_cast ncon_mono h 2 hA
  have h2 : (2 : ℤ) ^ e ≤ 6 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have h3 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h4 : (0 : ℤ) ≤ ncon h 2 A := by positivity
  have h5 : (2 : ℤ) ^ e * ncon h 2 A ≤ 6 ^ e * ncon h 2 X := mul_le_mul h2 h1 h4 (by positivity)
  have h6 : (0 : ℤ) ≤ 6 ^ e * ncon h 2 X := by positivity
  rw [need, pow_succ]
  nlinarith [h5, h6, h2, h3]

end LargeTrees.ManyLeaves.Anchor
