import Mathlib

/-!
# Tip congruence (`paper.tex`, Section 2, shifted construction)

The tip identity and the choice of `e ≡ 2 (mod 4)`, `18 ≤ e < 18 + 16k`, `b = 4t` with `kb < D` and
`E - e + k + 2k² + 4kb ≡ 0 (mod D)` for odd `D`. (The paper's last bound reads `0 ≤ t < D/(4k)`, i.e.
`kb < D`.)
-/

namespace LargeTrees.Fork

/-- **Tip congruence.** For odd `D` and `k ≥ 1` there are `t, e` with `18 ≤ e < 18 + 16k`,
`e ≡ 2 (mod 4)`, `k (4t) < D` and `D ∣ E - e + k + 2k² + 4k(4t)`. -/
theorem tipcong (k : ℕ) (hk : 1 ≤ k) (E : ℤ) (D : ℕ) (hD : Odd D) :
    ∃ t e : ℕ, 18 ≤ e ∧ e < 18 + 16 * k ∧ e % 4 = 2 ∧ k * (4 * t) < D ∧
      (D : ℤ) ∣ E - e + k + 2 * k ^ 2 + 4 * k * (4 * t) := by
  have hD0 : 0 < D := hD.pos
  have hD2 : D % 2 = 1 := Nat.odd_iff.1 hD
  have hcop : Nat.Coprime D 4 := by
    rw [Nat.coprime_comm]
    show Nat.gcd 4 D = 1
    rw [Nat.gcd_rec]
    have : D % 4 = 1 ∨ D % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  set c : ℤ := -E - k - 2 * k ^ 2 with hc
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = c % D :=
    ⟨(c % D).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hD0.ne'))⟩
  -- `y0 ≡ c (mod D)`, `y0 ≡ 2 (mod 4)`; `r + 1` is the paper's `y + 18 + 16k` reduced into `(0, 4D]`
  obtain ⟨y0, hyD, hy4⟩ := Nat.chineseRemainder hcop a 2
  have hyD' : y0 % D = a % D := hyD
  have hy4' : y0 % 4 = 2 := hy4
  obtain ⟨r, hr⟩ : ∃ r, r = (y0 + 17 + 16 * k) % (4 * D) := ⟨_, rfl⟩
  have hr4 : r % 4 = (y0 + 17 + 16 * k) % 4 := by
    rw [hr]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right 4 D)
  have hrD : r < 4 * D := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have e4 := Nat.div_add_mod (y0 + 17 + 16 * k) (4 * D)
  rw [← hr] at e4
  obtain ⟨t, ht⟩ : ∃ t, t = r / (16 * k) := ⟨_, rfl⟩
  have ht1 : 16 * (k * t) ≤ r := by
    have := Nat.mul_div_le r (16 * k); rw [← ht] at this; linarith
  have ht2 : r < 16 * (k * t) + 16 * k := by
    have := Nat.lt_mul_div_succ r (show 0 < 16 * k by omega); rw [← ht] at this; linarith
  refine ⟨t, 16 * (k * t) + 18 + 16 * k - (r + 1), by omega, by omega, by omega, ?_, ?_⟩
  · have : k * (4 * t) = 4 * (k * t) := by ring
    rw [this]; omega
  · have he : (((16 * (k * t) + 18 + 16 * k - (r + 1) : ℕ)) : ℤ) =
        16 * ((k : ℤ) * t) + 18 + 16 * k - (r + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e1 := Nat.div_add_mod y0 D
    have e2 := Nat.div_add_mod a D
    have e5 := Int.ediv_add_emod c D
    rw [hyD'] at e1
    rw [← ha] at e5
    generalize y0 / D = q1 at e1
    generalize a / D = q2 at e2
    generalize a % D = s at e1 e2
    generalize (y0 + 17 + 16 * k) / (4 * D) = q3 at e4
    have e1' : (D : ℤ) * q1 + s = y0 := by exact_mod_cast e1
    have e2' : (D : ℤ) * q2 + s = a := by exact_mod_cast e2
    have e4' : 4 * (D : ℤ) * q3 + r = y0 + 17 + 16 * k := by exact_mod_cast e4
    rw [he]
    exact ⟨-(c / D) + q1 - q2 - 4 * q3, by linear_combination e4' - e1' + e2' + e5 + hc⟩

end LargeTrees.Fork
