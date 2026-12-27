import LargeTrees.LongChains.Constants.ScaleFunctions

/-!
# Class 4: every wanted loss is possible

`tier_exp`: explicit load factor, windows and corrections with full loads at most 1 (`ge`, `gl` of `s4_ok`) and a loss of the supply at most `ρ` (`sup4_ok`). **`bwin_ok`**: windows of the main rows (`sb1`, `wideb`, `errb` of `SideNum`).
-/

noncomputable section
namespace LargeTrees.LongChains

/-- The constants for the loss `ρ`: load factor `3/8(1-ρ/4)`, windows and strings `ρ/1000`, corrections up to `ρ/10000`. -/
theorem tier_exp {ρ la l l₂ ε p₀ pe : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (a0 : 0 ≤ la) (a1 : la ≤ ρ/1000) (a2 : l ≤ ρ/1000) (a3 : l₂ ≤ ρ/1000) (a4 : ε ≤ ρ/1000) (a5 : p₀ ≤ ρ/10000) (a6 : pe ≤ ρ/10000) :
    3/8*(1 - ρ/4)*(1 + la)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) + (208 : ℕ)*pe + p₀ ≤ 1 ∧ 1 - 8/3*(3/8*(1 - ρ/4)) + los4 (ρ/1000) (ρ/1000) ε l l₂ ≤ ρ ∧
      3/8*(1 - ρ/4)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) ≤ 1 - ρ/8 ∧ 1 - 3/8*(1 - ρ/4)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) + los4 (ρ/1000) (ρ/1000) ε l l₂ ≤ ρ := by
  have ρ2 : ρ^2 ≤ ρ := by nlinarith only [h0, h1]
  have e : 3/8*(1 - ρ/4)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) = (1 - ρ/4)*((1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000))) := by ring
  have f1 : 1 ≤ (1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000)) := by nlinarith only [h0]
  have f2 : (1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000)) ≤ 1 + ρ/100 := by nlinarith only [h0, ρ2]
  have w0 : 0 ≤ 1 - ρ/4 := by linarith only [h1]
  have g1 := mul_le_mul_of_nonneg_left f1 w0
  have g2 := mul_le_mul_of_nonneg_left f2 w0
  have g3 : (1 - ρ/4)*(1 + ρ/100) ≤ 1 - 6/25*ρ := by nlinarith only [h0]
  have g4 : 3/8*(1 - ρ/4)*(1 + la)*(1 + 6*(ρ/1000))*(8/3 + 2*(ρ/1000)) = (1 - ρ/4)*((1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000))) + la*((1 - ρ/4)*((1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000)))) := by ring
  have g5 : la*((1 - ρ/4)*((1 + 6*(ρ/1000))*(1 + 3/4*(ρ/1000)))) ≤ la := mul_le_of_le_one_right a0 (by linarith only [g2, g3, h0])
  unfold los4
  refine ⟨?_, by linarith only [a2, a3, a4, h0], ?_, ?_⟩
  · rw [g4]; push_cast; linarith only [g2, g3, g5, a1, a5, a6, h0]
  · rw [e]; linarith only [g2, g3, h0]
  · rw [e]; linarith only [g1, a2, a3, a4, h0]

/-- **Windows of the main rows.** -/
theorem bwin_ok {T H b Nb qZ yc zs : ℕ} {δe δl ηe ηl εD : ℝ} (dle : δl ≤ δe) (hle : ηl ≤ ηe) (d1 : 2 ≤ δl*T) (hN : (H:ℝ) < Nb*(δl*T/2)) (he : Nb*(εD*b + qZ*(3 + yc + zs : ℕ)) ≤ ηl*T) :
    (0 < ⌊δl*T⌋₊ ∧ (⌊δl*T⌋₊ : ℝ) ≤ δe*T ∧ (⌊δl*T⌋₊ : ℝ) ≤ δl*T) ∧ H < Nb*⌊δl*T⌋₊ ∧ Nb*(εD*b + qZ*(3 + yc + zs : ℕ)) ≤ ηe*T ∧ Nb*(εD*b + qZ*(3 + yc + zs : ℕ)) ≤ ηl*T := by
  have h1 : (⌊δl*T⌋₊ : ℝ) ≤ δl*T := Nat.floor_le (by linarith only [d1])
  have h2 : δl*T < ⌊δl*T⌋₊ + 1 := Nat.lt_floor_add_one _
  have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have h3 : δl*T/2 ≤ (⌊δl*T⌋₊ : ℝ) := by linarith only [h2, d1]
  refine ⟨⟨Nat.floor_pos.2 (by linarith only [d1]), h1.trans (mul_le_mul_of_nonneg_right dle T0), h1⟩, ?_, he.trans (mul_le_mul_of_nonneg_right hle T0), he⟩
  have h4 := hN.trans_le (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) Nb))
  exact_mod_cast h4

end LargeTrees.LongChains
