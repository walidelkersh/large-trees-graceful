import LargeTrees.LongChains.Labelling.Joined

/-!
# Class 4: labelling side with all constants chosen

Small facts for the choice of the constants (`ex_big`, `sum_pw`) and the density of the frozen part (`frz_num`). Order of the choices: `kB` -> `U₁, ρ, β, ρ₂, X₀, X₁, u` -> bounds `r, c, W, yc` of the rows -> `j₀, B` -> every `b ≥ B`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

theorem ex_big (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∃ B : ℕ, ∀ b : ℕ, B ≤ b → C ≤ ε*b := by
  obtain ⟨B, hB⟩ := exists_nat_ge (C/ε)
  exact ⟨B, fun b hb => by
    have := (div_le_iff₀ h).1 (hB.trans (Nat.cast_le.2 hb)); linarith only [this]⟩

theorem sum_pw (U : ℕ) : ∀ k : ℕ, ∑ j : Fin k, 2^j.1*U ≤ 2^k*U
  | 0 => by simp
  | k+1 => by
    rw [Fin.sum_univ_castSucc]
    have h1 := sum_pw U k
    have h2 : 2^(k+1)*U = 2*(2^k*U) := by rw [pow_succ]; ring
    show ∑ j : Fin k, 2^j.1*U + 2^k*U ≤ _
    omega

/-- **Few pre-labelled packets.** For a bundle and an error `εB` there is a share `η`: `η b` labels and lengths of depth at least `b/4` can be fixed in advance. The size of the main rows does not occur. -/
theorem frz_num {A qB n Wb : ℕ} {εB β r₀ r₁ : ℝ} (hA : 0 < A) (hε : 0 < εB) (h0 : 0 < r₀) (h1 : 0 < r₁) (hW : 100*(n*Wb*εB) ≤ β) : ∃ η : ℝ, 0 < η ∧ ∀ U σ j₀ : ℕ, ∃ B : ℕ, ∀ b, B ≤ b → ∀ {X₂ y₂ T mJ H : ℕ} {εD : ℝ}, 0 ≤ εD → 2*εD ≤ εB → b ≤ 4*X₂ → 6*X₂ + 2 ≤ T → 2^mJ*U ≤ 4*H → (y₂:ℝ) ≤ η*b →
    ∃ nF : ℕ, FrzNum U A σ T j₀ qB X₂ y₂ mJ n Wb nF εD εB r₀ r₁ ∧ (nF:ℝ) ≤ β/10*H := by
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  obtain ⟨η, e0, e1, e3, e4⟩ : ∃ η : ℝ, 0 < η ∧ ((qB:ℝ)+1)*η ≤ εB/(96*A) ∧ η ≤ r₀^2/2000 ∧ η ≤ r₁^2/2000 := by
    refine ⟨min (εB/(96*A)/(qB+1)) (min (r₀^2/2000) (r₁^2/2000)), by positivity, ?_, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  refine ⟨η, e0, fun U σ j₀ => ⟨4*(6*(A*(2^j₀*U))+2*σ+2)+16*σ+17, fun b hb X₂ y₂ T mJ H εD d0 d1 hX hT hJ hy => ?_⟩⟩
  have b0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have XR : (b:ℝ) ≤ 4*X₂ := by exact_mod_cast hX
  have bl : ∀ {r : ℝ}, η ≤ r^2/2000 → (2*y₂ : ℝ) < r^2/240*X₂ := fun {r} h => by
    have h5 := mul_le_mul_of_nonneg_right h b0.le
    have h6 : 0 < r^2 := by linarith only [e0, h]
    have h7 := mul_le_mul_of_nonneg_left XR h6.le
    have h8 := mul_pos h6 b0
    linarith only [h5, h7, h8, hy]
  have hi : ∀ j, X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 → εD*(2^j*U : ℕ) + ((qB:ℝ)+1)*y₂ ≤ εB*(2^j*U : ℕ) := fun j hj => by
    have h5 : b ≤ 48*(A*(2^j*U)) := by omega
    have h6 : (b:ℝ) ≤ 48*(A*((2^j*U : ℕ):ℝ)) := by exact_mod_cast h5
    have h7 := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ (qB:ℝ)+1)
    have h8 := mul_le_mul_of_nonneg_right e1 b0.le
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ εB/(96*A))
    have h10 : εB/(96*A)*(48*(A*((2^j*U : ℕ):ℝ))) = εB/2*((2^j*U : ℕ):ℝ) := by field_simp; ring
    have h11 := mul_le_mul_of_nonneg_right d1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    linarith only [h7, h8, h9, h10, h11]
  refine ⟨_, ⟨by linarith only [d1, d0, hε], hT, fun j hj => ?_, hi, ⟨bl e3, bl e4⟩, le_rfl⟩, ?_⟩
  · have h5 := Nat.mul_le_mul_left A (Nat.mul_le_mul_right U (Nat.pow_le_pow_right two_pos hj.le)); omega
  · have h5 : ∑ j : Fin mJ, ((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0 : ℕ):ℝ) ≤ εB*(4*H) := by
      refine (sum_le_sum (g := fun j : Fin mJ => εB*((2^j.1*U : ℕ):ℝ)) fun j _ => ?_).trans ?_
      · have p0 : (0:ℝ) ≤ ((2^j.1*U : ℕ):ℝ) := Nat.cast_nonneg _
        show _ ≤ εB*((2^j.1*U : ℕ):ℝ)
        split_ifs with h
        · have h6 := hi j h
          have h7 := mul_nonneg d0 p0
          have h8 : (0:ℝ) ≤ qB*y₂ := by positivity
          linarith only [h6, h7, h8]
        · rw [Nat.cast_zero]; exact mul_nonneg hε.le p0
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (sum_pw U mJ).trans hJ) hε.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ n*Wb)
    have h7 := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α := ℝ) H)
    have h8 : (0:ℝ) ≤ n*Wb*εB*H := by positivity
    push_cast at h6 ⊢
    linarith only [h6, h7, h8]

end LargeTrees.LongChains
