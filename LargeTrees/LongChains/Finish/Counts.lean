import Mathlib

/-!
# Classes 3/4: the counts of the finish

`S = nT + nS + 1`: vertices left to the greedy finish. **`cnt_ok`**: the conditions `big`, `n1`-`n5`, `he` of `SideNum` hold with `e₀ = ρH/3`, if `S` and `T` are small shares of `H` and the number of holes is right up to `ρH/12`.
-/

noncomputable section
namespace LargeTrees.LongChains

theorem cnt_ok {u b T H nT nU W nI nS kB : ℕ} {ρ c₁ qh ε β : ℝ} (hH : 20*(u*b) + 2*T = H) (H0 : 0 < H) (ρ0 : 0 < ρ) (β0 : 0 ≤ β) (hS : (nT + nS + 1 : ℝ) ≤ β*H) (b1 : 100*(kB+2)^2*β < c₁) (b2 : 100*(kB+2)^2*β ≤ ρ/6) (hT : 16*(T:ℝ) ≤ ρ*H)
    (hU : (nU*W : ℝ) ≤ β*H) (hε : ε ≤ ρ/12) (i1 : qh*H ≤ nI + ρ*H/24) (i2 : (nI:ℝ) ≤ qh*H + ρ*H/48) :
    (((2*(kB+1)+3)*((2*(kB+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + nS) + 2*(kB+1+1)*((kB+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H ∧ 2*(qh*H) + ε*H + 2*(nU*W : ℕ) ≤ 2*nI + ρ*H/3 ∧ (6*nI : ℝ) + ε*H ≤ 6*(qh*H) + ρ*H/3 ∧ (7*nI : ℝ) + ε*H ≤ 7*(qh*H) + ρ*H/3 ∧
      ((3*(3*nT+1) + nS : ℕ) : ℝ) ≤ ρ*H/3 ∧ (((kB+1)*(3*nT) + 1 + (4*H/5 - 16*(u*b)) : ℕ) : ℝ) ≤ ρ*H/3 ∧ 3*(ρ*H/3) ≤ ρ*H := by
  have h0 : (0:ℝ) < H := by exact_mod_cast H0
  have k0 : (0:ℝ) ≤ kB := Nat.cast_nonneg _
  have n0 : (0:ℝ) ≤ nT := Nat.cast_nonneg _
  have s0 : (0:ℝ) ≤ nS := Nat.cast_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (kB+2)^2 := ⟨_, rfl⟩
  have K4 : 4 ≤ K := by rw [hK]; nlinarith only [k0]
  have Kk : (kB:ℝ) + 1 ≤ K := by rw [hK]; nlinarith only [k0]
  have K1 : (2*(kB+1)+3 : ℝ)^2 ≤ 7*K := by rw [hK]; nlinarith only [k0]
  rw [← hK] at b1 b2
  have S1 := mul_le_mul_of_nonneg_left hS (by linarith only [K4] : 0 ≤ 100*K)
  have S2 := mul_lt_mul_of_pos_right b1 h0
  have S3 := mul_le_mul_of_nonneg_right b2 h0.le
  have KT := mul_le_mul_of_nonneg_right K4 n0
  have KS := mul_le_mul_of_nonneg_right K4 s0
  have βH : β*H*400 ≤ ρ/6*H := by
    have := mul_le_mul_of_nonneg_right K4 (mul_nonneg β0 h0.le); linarith only [this, S3]
  have εH := mul_le_mul_of_nonneg_right hε h0.le
  have ρH : 0 < ρ*H := mul_pos ρ0 h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith only []⟩
  · have e : (((2*(kB+1)+3)*((2*(kB+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + nS) + 2*(kB+1+1)*((kB+1+1)*(3*nT+1))) : ℕ) : ℝ) = (2*(kB+1)+3 : ℝ)^2*(3*nT) + (27*nT + 9 + 3*nS) + 2*K*(3*nT+1) := by rw [hK]; push_cast; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right K1 (by positivity : (0:ℝ) ≤ 3*nT)
    linarith only [this, S1, S2, KT, KS, K4]
  · push_cast; linarith only [hU, βH, εH, i1, ρH]
  · linarith only [εH, i2, ρH]
  · linarith only [εH, i2, ρH]
  · push_cast; linarith only [hS, βH, ρH, n0, s0]
  · have h1 : (kB+1)*(3*nT) + 1 + (4*H/5 - 16*(u*b)) ≤ (kB+1)*(3*nT) + 1 + 2*T := by omega
    have h2 : (((kB+1)*(3*nT) + 1 + 2*T : ℕ) : ℝ) = 3*((kB+1)*nT) + 1 + 2*T := by push_cast; ring
    refine (Nat.cast_le.2 h1).trans ?_
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right Kk n0
    linarith only [h3, S1, S3, KS, K4, hT, ρH, KT]

end LargeTrees.LongChains
